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
def q11EdgeS004G025082F01U : Rat := ((20814650595135456643909 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082F01LogArgument : Rat := ((458165770618308662489695188454089089626800281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082F01AtanArgument : Rat := ((20814650595135456643909 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082F01U_exact : q11EdgeS004G025082X + frequencyEdge 1 = q11EdgeS004G025082F01U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 2 + (3 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (20814650595135456643909 : Int) * 5950252330075164205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G025082X + frequencyEdge 1) = N3.frac (20814650595135456643909) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082F01U = N3.frac (20814650595135456643909) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20814650595135456643909 : Int) * 5950252330075164205000 = (20814650595135456643909 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X + frequencyEdge 1) = q11EdgeS004G025082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082F01LogArgument_exact : q11EdgeS004G025082F01U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082F01LogArgument := by
  have hBridge1 : q11EdgeS004G025082F01U = N3.frac (20814650595135456643909) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20814650595135456643909 : Int) * (20814650595135456643909 : Int) * (35405502791564920871873344957713282025000000 : Int) = (433249679397572819452492688454089089626800281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082F01U * q11EdgeS004G025082F01U) = N3.frac (433249679397572819452492688454089089626800281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01U ^ 2) = (q11EdgeS004G025082F01U * q11EdgeS004G025082F01U) := pow_two q11EdgeS004G025082F01U
  have hBridge8 : (q11EdgeS004G025082F01U ^ 2) = N3.frac (433249679397572819452492688454089089626800281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((433249679397572819452492688454089089626800281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (458165770618308662489695188454089089626800281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082F01U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (458165770618308662489695188454089089626800281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082F01LogArgument = N3.frac (458165770618308662489695188454089089626800281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (458165770618308662489695188454089089626800281 : Int) * 35405502791564920871873344957713282025000000 = (458165770618308662489695188454089089626800281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082F01U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082F01AtanArgument_exact : q11EdgeS004G025082F01U / q11EdgeS004G025082Y = q11EdgeS004G025082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G025082F01U = N3.frac (20814650595135456643909) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20814650595135456643909 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (20814650595135456643909 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082F01U / q11EdgeS004G025082Y) = N3.frac (20814650595135456643909) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082F01AtanArgument = N3.frac (20814650595135456643909) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20814650595135456643909 : Int) * 4991602069550000000000 = (20814650595135456643909 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082F01U / q11EdgeS004G025082Y) = q11EdgeS004G025082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082F01LogK : Int := 4
def q11EdgeS004G025082F01LogDown : Rat := ((222316515321 : Rat) / 274877906944)
def q11EdgeS004G025082F01LogUp : Rat := ((889266061285 : Rat) / 1099511627776)
def q11EdgeS004G025082F01LogY : Rat := ((-52561391623 : Rat) / 497194422265)
theorem q11EdgeS004G025082F01LogK_exact : logRed q11EdgeS004G025082F01LogArgument = q11EdgeS004G025082F01LogK := by
  have hBridge1 : q11EdgeS004G025082F01LogArgument = N3.frac (458165770618308662489695188454089089626800281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17138371126514674322554457148109588206913879 : Int) * 458165770618308662489695188454089089626800281 + (221779508698091252940634515793577659009920660 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082F01LogArgument.num = (458165770618308662489695188454089089626800281 : Int) ∧ q11EdgeS004G025082F01LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (-17138371126514674322554457148109588206913879) (221779508698091252940634515793577659009920660) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 458165770618308662489695188454089089626800281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (458165770618308662489695188454089089626800281 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 458165770618308662489695188454089089626800281 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (566488044665038733949973519323412512400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (458165770618308662489695188454089089626800281 : Int) * 1 * (566488044665038733949973519323412512400000000 : Int) = (458165770618308662489695188454089089626800281 : Int) * 35405502791564920871873344957713282025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082F01LogArgument / pow2z (4 : Int)) = N3.frac (458165770618308662489695188454089089626800281) (566488044665038733949973519323412512400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (566488044665038733949973519323412512400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566488044665038733949973519323412512399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (458165770618308662489695188454089089626800281 : Int) * 3 ≤ (4 : Int) * 566488044665038733949973519323412512400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891454866805228948330808511931382780719599157 rfl
  have hBridge42 : (q11EdgeS004G025082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (566488044665038733949973519323412512400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566488044665038733949973519323412512399999999 rfl
  have hInt45 : (2 : Int) * 566488044665038733949973519323412512400000000 ≤ (458165770618308662489695188454089089626800281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241521222524848519569138526715442244080400843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G025082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 458165770618308662489695188454089089626800281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G025082F01LogDown_exact : rdn (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK) = q11EdgeS004G025082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogArgument = N3.frac (458165770618308662489695188454089089626800281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (566488044665038733949973519323412512400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458165770618308662489695188454089089626800281 : Int) * 1 * (566488044665038733949973519323412512400000000 : Int) = (458165770618308662489695188454089089626800281 : Int) * 35405502791564920871873344957713282025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK) = N3.frac (458165770618308662489695188454089089626800281) (566488044665038733949973519323412512400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (566488044665038733949973519323412512400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (889266061284 : Int) * 566488044665038733949973519323412512400000000 ≤ (458165770618308662489695188454089089626800281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28327445055226458399666510974323395164205056 rfl
  have hInt18 : (458165770618308662489695188454089089626800281 : Int) * 1099511627776 < ((889266061284 : Int)+1) * 566488044665038733949973519323412512400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538160599609812275550307008349089117235794943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK)) = N3.frac (889266061284) 1099511627776 := root129_rdn_cert (889266061284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F01LogDown = N3.frac (222316515321) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (889266061284 : Int) * 274877906944 = (222316515321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK)) = q11EdgeS004G025082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F01LogUp_exact : rup (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK) = q11EdgeS004G025082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogArgument = N3.frac (458165770618308662489695188454089089626800281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (566488044665038733949973519323412512400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458165770618308662489695188454089089626800281 : Int) * 1 * (566488044665038733949973519323412512400000000 : Int) = (458165770618308662489695188454089089626800281 : Int) * 35405502791564920871873344957713282025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK) = N3.frac (458165770618308662489695188454089089626800281) (566488044665038733949973519323412512400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (566488044665038733949973519323412512400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((889266061285 : Int)-1) * 566488044665038733949973519323412512400000000 < (458165770618308662489695188454089089626800281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28327445055226458399666510974323395164205055 rfl
  have hInt18 : (458165770618308662489695188454089089626800281 : Int) * 1099511627776 ≤ (889266061285 : Int) * 566488044665038733949973519323412512400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538160599609812275550307008349089117235794944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK)) = N3.frac (889266061285) 1099511627776 := root129_rup_cert (889266061285 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F01LogUp = N3.frac (889266061285) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (889266061285 : Int) * 1099511627776 = (889266061285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082F01LogArgument / pow2z q11EdgeS004G025082F01LogK)) = q11EdgeS004G025082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F01LogY_exact : logCoordinate q11EdgeS004G025082F01LogDown = q11EdgeS004G025082F01LogY := by
  have hBridge1 : q11EdgeS004G025082F01LogDown = N3.frac (222316515321) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((222316515321 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-52561391623 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082F01LogDown - (1 : Rat)) = N3.frac (-52561391623) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((222316515321 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (497194422265 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082F01LogDown + (1 : Rat)) = N3.frac (497194422265) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52561391623 : Int) * 274877906944 * (497194422265 : Int) = (-52561391623 : Int) * 274877906944 * (497194422265 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082F01LogDown - (1 : Rat)) / (q11EdgeS004G025082F01LogDown + (1 : Rat))) = N3.frac (-52561391623) (497194422265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082F01LogDown = ((q11EdgeS004G025082F01LogDown - (1 : Rat)) / (q11EdgeS004G025082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082F01LogDown = N3.frac (-52561391623) (497194422265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt23 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52561391623 : Int) * 497194422265 = (-52561391623 : Int) * 497194422265 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082F01LogDown = q11EdgeS004G025082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082F01LogH0 : Rat := ((642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212 : Rat) / 639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125)
def q11EdgeS004G025082F01LogH1 : Rat := ((868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303 : Rat) / 2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125)
def q11EdgeS004G025082F01LogH2 : Rat := ((2110590561351088803096293402907058397933880442059869823825698081313355232 : Rat) / 10468651007537756055253470182324648531951611180336359780620125433062453125)
def q11EdgeS004G025082F01LogH3 : Rat := ((6102856089637218596413640569950389448332570231183 : Rat) / 42348518931548115841432741409316685872142335583125)
def q11EdgeS004G025082F01LogH4 : Rat := ((2744089527849815776199636 : Rat) / 24473027059611285645292275)
def q11EdgeS004G025082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F01LogP1 : Rat := ((2762699889346374574129 : Rat) / 247202293531427127730225)
def q11EdgeS004G025082F01LogP2 : Rat := ((7632510678594470316117196488965046116108641 : Rat) / 61108973927197858357045802899446877160378550625)
def q11EdgeS004G025082F01LogP3 : Rat := ((21086336407187965454183978103094348568571905499074825013071948689 : Rat) / 15106278510155492143222900695995163826770001703227070390505231505140625)
def q11EdgeS004G025082F01LogP4 : Rat := ((58255219258858621755390470359644126823595278453358283187264371909521988606188514866881 : Rat) / 3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625)
def q11EdgeS004G025082F01LogP5 : Rat := ((160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649 : Rat) / 923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625)
def q11EdgeS004G025082F01LogP6 : Rat := ((444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721 : Rat) / 228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625)
theorem q11EdgeS004G025082F01LogH6_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 6 0 = q11EdgeS004G025082F01LogH6 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082F01LogH5_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 5 1 = q11EdgeS004G025082F01LogH5 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2762699889346374574129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 247202293531427127730225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH6)) = q11EdgeS004G025082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 5 0 q11EdgeS004G025082F01LogH6 q11EdgeS004G025082F01LogH5 q11EdgeS004G025082F01LogH6_exact hBridge32
theorem q11EdgeS004G025082F01LogH4_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 4 2 = q11EdgeS004G025082F01LogH4 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH4 = N3.frac (2744089527849815776199636) (24473027059611285645292275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2719225228845698405032475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2762699889346374574129 : Int) * (1 : Int) * (2719225228845698405032475 : Int) = (2762699889346374574129 : Int) * 247202293531427127730225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH5) = N3.frac (2762699889346374574129) (2719225228845698405032475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2719225228845698405032475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24473027059611285645292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2719225228845698405032475 + (2762699889346374574129 : Int) * 9) * (24473027059611285645292275 : Int) = (2744089527849815776199636 : Int) * 9 * 2719225228845698405032475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH5)) = N3.frac (2744089527849815776199636) (24473027059611285645292275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24473027059611285645292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24473027059611285645292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2744089527849815776199636 : Int) * 24473027059611285645292275 = (2744089527849815776199636 : Int) * 24473027059611285645292275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH5)) = q11EdgeS004G025082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 4 1 q11EdgeS004G025082F01LogH5 q11EdgeS004G025082F01LogH4 q11EdgeS004G025082F01LogH5_exact hBridge32
theorem q11EdgeS004G025082F01LogH3_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 3 3 = q11EdgeS004G025082F01LogH3 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH3 = N3.frac (6102856089637218596413640569950389448332570231183) (42348518931548115841432741409316685872142335583125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F01LogH4 = N3.frac (2744089527849815776199636) (24473027059611285645292275) := rfl
  have hInt19 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24473027059611285645292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6049788418792587977347534487045240838877476511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2762699889346374574129 : Int) * (2744089527849815776199636 : Int) * (6049788418792587977347534487045240838877476511875 : Int) = (7581095834947231295158011843592658493584817044 : Int) * 247202293531427127730225 * 24473027059611285645292275 := rfl
  have hBridge23 : ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH4) = N3.frac (7581095834947231295158011843592658493584817044) (6049788418792587977347534487045240838877476511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6049788418792587977347534487045240838877476511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42348518931548115841432741409316685872142335583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6049788418792587977347534487045240838877476511875 + (7581095834947231295158011843592658493584817044 : Int) * 7) * (42348518931548115841432741409316685872142335583125 : Int) = (6102856089637218596413640569950389448332570231183 : Int) * 7 * 6049788418792587977347534487045240838877476511875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH4)) = N3.frac (6102856089637218596413640569950389448332570231183) (42348518931548115841432741409316685872142335583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42348518931548115841432741409316685872142335583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42348518931548115841432741409316685872142335583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6102856089637218596413640569950389448332570231183 : Int) * 42348518931548115841432741409316685872142335583125 = (6102856089637218596413640569950389448332570231183 : Int) * 42348518931548115841432741409316685872142335583125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH4)) = q11EdgeS004G025082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 3 2 q11EdgeS004G025082F01LogH4 q11EdgeS004G025082F01LogH3 q11EdgeS004G025082F01LogH4_exact hBridge32
theorem q11EdgeS004G025082F01LogH2_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 2 4 = q11EdgeS004G025082F01LogH2 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH2 = N3.frac (2110590561351088803096293402907058397933880442059869823825698081313355232) (10468651007537756055253470182324648531951611180336359780620125433062453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F01LogH3 = N3.frac (6102856089637218596413640569950389448332570231183) (42348518931548115841432741409316685872142335583125) := rfl
  have hInt19 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42348518931548115841432741409316685872142335583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2762699889346374574129 : Int) * (6102856089637218596413640569950389448332570231183 : Int) * (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) = (16860359843537592045599366442128691543558205992597867701672994700864607 : Int) * 247202293531427127730225 * 42348518931548115841432741409316685872142335583125 := rfl
  have hBridge23 : ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH3) = N3.frac (16860359843537592045599366442128691543558205992597867701672994700864607) (10468651007537756055253470182324648531951611180336359780620125433062453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10468651007537756055253470182324648531951611180336359780620125433062453125 + (16860359843537592045599366442128691543558205992597867701672994700864607 : Int) * 5) * (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) = (2110590561351088803096293402907058397933880442059869823825698081313355232 : Int) * 5 * 10468651007537756055253470182324648531951611180336359780620125433062453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH3)) = N3.frac (2110590561351088803096293402907058397933880442059869823825698081313355232) (10468651007537756055253470182324648531951611180336359780620125433062453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2110590561351088803096293402907058397933880442059869823825698081313355232 : Int) * 10468651007537756055253470182324648531951611180336359780620125433062453125 = (2110590561351088803096293402907058397933880442059869823825698081313355232 : Int) * 10468651007537756055253470182324648531951611180336359780620125433062453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH3)) = q11EdgeS004G025082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 2 3 q11EdgeS004G025082F01LogH3 q11EdgeS004G025082F01LogH2 q11EdgeS004G025082F01LogH3_exact hBridge32
theorem q11EdgeS004G025082F01LogH1_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 1 5 = q11EdgeS004G025082F01LogH1 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH1 = N3.frac (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303) (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F01LogH2 = N3.frac (2110590561351088803096293402907058397933880442059869823825698081313355232) (10468651007537756055253470182324648531951611180336359780620125433062453125) := rfl
  have hInt19 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10468651007537756055253470182324648531951611180336359780620125433062453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2762699889346374574129 : Int) * (2110590561351088803096293402907058397933880442059869823825698081313355232 : Int) * (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) = (5830928310300155633191943071545701477298813889770554145256595314340723904105015079484093992928 : Int) * 247202293531427127730225 * 10468651007537756055253470182324648531951611180336359780620125433062453125 := rfl
  have hBridge23 : ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH2) = N3.frac (5830928310300155633191943071545701477298813889770554145256595314340723904105015079484093992928) (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 + (5830928310300155633191943071545701477298813889770554145256595314340723904105015079484093992928 : Int) * 3) * (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) = (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303 : Int) * 3 * 2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH2)) = N3.frac (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303) (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303 : Int) * 2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 = (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303 : Int) * 2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH2)) = q11EdgeS004G025082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 1 4 q11EdgeS004G025082F01LogH2 q11EdgeS004G025082F01LogH1 q11EdgeS004G025082F01LogH2_exact hBridge32
theorem q11EdgeS004G025082F01LogH0_exact : hsum (q11EdgeS004G025082F01LogY ^ 2) 0 6 = q11EdgeS004G025082F01LogH0 := by
  have hBridge1 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt2 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge6 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge8 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F01LogH0 = N3.frac (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212) (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F01LogH1 = N3.frac (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303) (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125) := rfl
  have hInt19 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2762699889346374574129 : Int) * (868455774724773061326261360313960374389945968333575072769879200319366818164224013462467996727303 : Int) * (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) = (2399282672734350541196416484227422710079998415843864301475374774908440565521980628196461714471389876461078342371744087 : Int) * 247202293531427127730225 * 2587874539243418717079208251727244018737941463331413555873867815015078282780356995148951708203125 := rfl
  have hBridge23 : ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH1) = N3.frac (2399282672734350541196416484227422710079998415843864301475374774908440565521980628196461714471389876461078342371744087) (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 + (2399282672734350541196416484227422710079998415843864301475374774908440565521980628196461714471389876461078342371744087 : Int) * 1) * (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) = (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212 : Int) * 1 * 639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH1)) = N3.frac (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212) (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212 : Int) * 639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 = (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212 : Int) * 639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F01LogY ^ 2) * q11EdgeS004G025082F01LogH1)) = q11EdgeS004G025082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 0 5 q11EdgeS004G025082F01LogH1 q11EdgeS004G025082F01LogH0 q11EdgeS004G025082F01LogH1_exact hBridge32
theorem q11EdgeS004G025082F01LogP0_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F01LogP0 := by
  have hBridge1 : q11EdgeS004G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082F01LogP1_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F01LogP1 := by
  have hBridge1 : q11EdgeS004G025082F01LogP1 = N3.frac (2762699889346374574129) (247202293531427127730225) := rfl
  have hBridge2 : q11EdgeS004G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt4 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge8 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge10 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2762699889346374574129 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 1 * 247202293531427127730225 := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogP0 * (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2762699889346374574129 : Int) * 247202293531427127730225 = (2762699889346374574129 : Int) * 247202293531427127730225 := rfl
  have hBridge19 : (q11EdgeS004G025082F01LogP0 * (q11EdgeS004G025082F01LogY ^ 2)) = q11EdgeS004G025082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 0 q11EdgeS004G025082F01LogP0 q11EdgeS004G025082F01LogP1 q11EdgeS004G025082F01LogP0_exact hBridge19
theorem q11EdgeS004G025082F01LogP2_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F01LogP2 := by
  have hBridge1 : q11EdgeS004G025082F01LogP2 = N3.frac (7632510678594470316117196488965046116108641) (61108973927197858357045802899446877160378550625) := rfl
  have hBridge2 : q11EdgeS004G025082F01LogP1 = N3.frac (2762699889346374574129) (247202293531427127730225) := rfl
  have hBridge3 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt4 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge8 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge10 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge9.trans hBridge8
  have hInt11 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61108973927197858357045802899446877160378550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2762699889346374574129 : Int) * (2762699889346374574129 : Int) * (61108973927197858357045802899446877160378550625 : Int) = (7632510678594470316117196488965046116108641 : Int) * 247202293531427127730225 * 247202293531427127730225 := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogP1 * (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (7632510678594470316117196488965046116108641) (61108973927197858357045802899446877160378550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61108973927197858357045802899446877160378550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61108973927197858357045802899446877160378550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7632510678594470316117196488965046116108641 : Int) * 61108973927197858357045802899446877160378550625 = (7632510678594470316117196488965046116108641 : Int) * 61108973927197858357045802899446877160378550625 := rfl
  have hBridge19 : (q11EdgeS004G025082F01LogP1 * (q11EdgeS004G025082F01LogY ^ 2)) = q11EdgeS004G025082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 1 q11EdgeS004G025082F01LogP1 q11EdgeS004G025082F01LogP2 q11EdgeS004G025082F01LogP1_exact hBridge19
theorem q11EdgeS004G025082F01LogP3_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F01LogP3 := by
  have hBridge1 : q11EdgeS004G025082F01LogP3 = N3.frac (21086336407187965454183978103094348568571905499074825013071948689) (15106278510155492143222900695995163826770001703227070390505231505140625) := rfl
  have hBridge2 : q11EdgeS004G025082F01LogP2 = N3.frac (7632510678594470316117196488965046116108641) (61108973927197858357045802899446877160378550625) := rfl
  have hBridge3 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt4 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge8 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge10 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge9.trans hBridge8
  have hInt11 : (61108973927197858357045802899446877160378550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15106278510155492143222900695995163826770001703227070390505231505140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7632510678594470316117196488965046116108641 : Int) * (2762699889346374574129 : Int) * (15106278510155492143222900695995163826770001703227070390505231505140625 : Int) = (21086336407187965454183978103094348568571905499074825013071948689 : Int) * 61108973927197858357045802899446877160378550625 * 247202293531427127730225 := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogP2 * (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (21086336407187965454183978103094348568571905499074825013071948689) (15106278510155492143222900695995163826770001703227070390505231505140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15106278510155492143222900695995163826770001703227070390505231505140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15106278510155492143222900695995163826770001703227070390505231505140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21086336407187965454183978103094348568571905499074825013071948689 : Int) * 15106278510155492143222900695995163826770001703227070390505231505140625 = (21086336407187965454183978103094348568571905499074825013071948689 : Int) * 15106278510155492143222900695995163826770001703227070390505231505140625 := rfl
  have hBridge19 : (q11EdgeS004G025082F01LogP2 * (q11EdgeS004G025082F01LogY ^ 2)) = q11EdgeS004G025082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 2 q11EdgeS004G025082F01LogP2 q11EdgeS004G025082F01LogP3 q11EdgeS004G025082F01LogP2_exact hBridge19
theorem q11EdgeS004G025082F01LogP4_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F01LogP4 := by
  have hBridge1 : q11EdgeS004G025082F01LogP4 = N3.frac (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881) (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625) := rfl
  have hBridge2 : q11EdgeS004G025082F01LogP3 = N3.frac (21086336407187965454183978103094348568571905499074825013071948689) (15106278510155492143222900695995163826770001703227070390505231505140625) := rfl
  have hBridge3 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt4 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge8 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge10 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge9.trans hBridge8
  have hInt11 : (15106278510155492143222900695995163826770001703227070390505231505140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21086336407187965454183978103094348568571905499074825013071948689 : Int) * (2762699889346374574129 : Int) * (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 : Int) = (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881 : Int) * 15106278510155492143222900695995163826770001703227070390505231505140625 * 247202293531427127730225 := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogP3 * (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881) (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881 : Int) * 3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 = (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881 : Int) * 3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 := rfl
  have hBridge19 : (q11EdgeS004G025082F01LogP3 * (q11EdgeS004G025082F01LogY ^ 2)) = q11EdgeS004G025082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 3 q11EdgeS004G025082F01LogP3 q11EdgeS004G025082F01LogP4 q11EdgeS004G025082F01LogP3_exact hBridge19
theorem q11EdgeS004G025082F01LogP5_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F01LogP5 := by
  have hBridge1 : q11EdgeS004G025082F01LogP5 = N3.frac (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649) (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625) := rfl
  have hBridge2 : q11EdgeS004G025082F01LogP4 = N3.frac (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881) (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625) := rfl
  have hBridge3 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt4 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge8 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge10 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge9.trans hBridge8
  have hInt11 : (3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58255219258858621755390470359644126823595278453358283187264371909521988606188514866881 : Int) * (2762699889346374574129 : Int) * (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 : Int) = (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649 : Int) * 3734306694434947643692941200183613302652152183739413500539491796558554520606575750575687890625 * 247202293531427127730225 := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogP4 * (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649) (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649 : Int) * 923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 = (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649 : Int) * 923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 := rfl
  have hBridge19 : (q11EdgeS004G025082F01LogP4 * (q11EdgeS004G025082F01LogY ^ 2)) = q11EdgeS004G025082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 4 q11EdgeS004G025082F01LogP4 q11EdgeS004G025082F01LogP5 q11EdgeS004G025082F01LogP4_exact hBridge19
theorem q11EdgeS004G025082F01LogP6_exact : (q11EdgeS004G025082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F01LogP6 := by
  have hBridge1 : q11EdgeS004G025082F01LogP6 = N3.frac (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721) (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625) := rfl
  have hBridge2 : q11EdgeS004G025082F01LogP5 = N3.frac (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649) (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625) := rfl
  have hBridge3 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hInt4 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge8 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge10 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge9.trans hBridge8
  have hInt11 : (923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160941687800297503351888911735389887835975330260535900721622991616934393542071624059236725607115891501521649 : Int) * (2762699889346374574129 : Int) * (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 : Int) = (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721 : Int) * 923129179614081277543157273226480284750102479016834071109099570791792485176092789721291439861076392352665674306640625 * 247202293531427127730225 := rfl
  have hBridge15 : (q11EdgeS004G025082F01LogP5 * (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721) (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721 : Int) * 228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 = (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721 : Int) * 228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 := rfl
  have hBridge19 : (q11EdgeS004G025082F01LogP5 * (q11EdgeS004G025082F01LogY ^ 2)) = q11EdgeS004G025082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01LogY ^ 2) 5 q11EdgeS004G025082F01LogP5 q11EdgeS004G025082F01LogP6 q11EdgeS004G025082F01LogP5_exact hBridge19
def q11EdgeS004G025082F01LogPositive : QI := ⟨((1407574889699 : Rat) / 549755813888), ((2815149779401 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F01LogPositive_exact : logPos q11EdgeS004G025082F01LogArgument q11EdgeS004G025082F01LogK = q11EdgeS004G025082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082F01LogArgument q11EdgeS004G025082F01LogK q11EdgeS004G025082F01LogDown q11EdgeS004G025082F01LogUp q11EdgeS004G025082F01LogY q11EdgeS004G025082F01LogH0 q11EdgeS004G025082F01LogP6 q11EdgeS004G025082F01LogPositive
    q11EdgeS004G025082F01LogDown_exact q11EdgeS004G025082F01LogUp_exact q11EdgeS004G025082F01LogY_exact q11EdgeS004G025082F01LogH0_exact q11EdgeS004G025082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F01LogDown = N3.frac (222316515321) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G025082F01LogUp = N3.frac (889266061285) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F01LogY = N3.frac (-52561391623) (497194422265) := rfl
  have hBridge7 : q11EdgeS004G025082F01LogH0 = N3.frac (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212) (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125) := rfl
  have hBridge8 : q11EdgeS004G025082F01LogP6 = N3.frac (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721) (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (222316515321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222316515320 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (497194422265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497194422264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52561391623 : Int) * 1 < (0 : Int) * 497194422265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52561391622 rfl
  have hBridge16 : q11EdgeS004G025082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082F01LogY) = N3.frac (52561391623) (497194422265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52561391623) (497194422265))
  have hInt18 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52561391623 : Int) * (642127804145292675878604406830178260041901016374509875580081377333620632792554283905051429538197329776858390636873697212 : Int) * (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) = (-33751130985697771128808931834094615580963091711062349205045661572241669604722521834819733935913179887854333072878234783547855255076 : Int) * 497194422265 * 639728521472558325337407990345950837331821017958666011278606002558712192227032303276854967823725939900397312294501953125 := rfl
  have hBridge22 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0) = N3.frac (-33751130985697771128808931834094615580963091711062349205045661572241669604722521834819733935913179887854333072878234783547855255076) (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33751130985697771128808931834094615580963091711062349205045661572241669604722521834819733935913179887854333072878234783547855255076 : Int) * (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) = (-67502261971395542257617863668189231161926183422124698410091323144483339209445043669639467871826359775708666145756469567095710510152 : Int) * 1 * 318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) = N3.frac (-67502261971395542257617863668189231161926183422124698410091323144483339209445043669639467871826359775708666145756469567095710510152) (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113459593354821766876611021619999128273262471259944633691810110172693129669536153300493311560888062917700112243163086679498198422206212593336392822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52561391623 : Int) * (444633583077100675248671146914704912326234437854479906428486108067720167061974180286170977887436042162351098914184692527848818721 : Int) * (113459593354821766876611021619999128273262471259944633691810110172693129669536153300493311560888062917700112243163086679498198422206212593336392822265625 : Int) = (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * 497194422265 * 228199650426385635343308071654155623823372722686641207289831964850337075954156276058627822669643083627041767339049146320974161385801025390625 := rfl
  have hBridge32 : ((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) = N3.frac (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183) (113459593354821766876611021619999128273262471259944633691810110172693129669536153300493311560888062917700112243163086679498198422206212593336392822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (497194422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52561391623 : Int) * (-52561391623 : Int) * (247202293531427127730225 : Int) = (2762699889346374574129 : Int) * 497194422265 * 497194422265 := rfl
  have hBridge37 : (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) = N3.frac (2762699889346374574129) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082F01LogY ^ 2) = (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogY) := pow_two q11EdgeS004G025082F01LogY
  have hBridge39 : (q11EdgeS004G025082F01LogY ^ 2) = N3.frac (2762699889346374574129) (247202293531427127730225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 247202293531427127730225 - (2762699889346374574129 : Int) * 1) * (247202293531427127730225 : Int) = (244439593642080753156096 : Int) * 1 * 247202293531427127730225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2)) = N3.frac (244439593642080753156096) (247202293531427127730225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (113459593354821766876611021619999128273262471259944633691810110172693129669536153300493311560888062917700112243163086679498198422206212593336392822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (247202293531427127730225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (112191584059564961901988992642603111683710166203884367474978951158699084982245359292491580524757099089339526274123099048782055750956833203814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (244439593642080753156096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * 247202293531427127730225 * (112191584059564961901988992642603111683710166203884367474978951158699084982245359292491580524757099089339526274123099048782055750956833203814400000000000 : Int) = (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * 113459593354821766876611021619999128273262471259944633691810110172693129669536153300493311560888062917700112243163086679498198422206212593336392822265625 * (244439593642080753156096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))) = N3.frac (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183) (112191584059564961901988992642603111683710166203884367474978951158699084982245359292491580524757099089339526274123099048782055750956833203814400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (112191584059564961901988992642603111683710166203884367474978951158699084982245359292491580524757099089339526274123099048782055750956833203814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * (56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 : Int) = (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * 1 * 112191584059564961901988992642603111683710166203884367474978951158699084982245359292491580524757099089339526274123099048782055750956833203814400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2)))) = N3.frac (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183) (56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G025082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G025082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((889266061285 : Int) * 274877906944 - (222316515321 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G025082F01LogUp - q11EdgeS004G025082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (889266061284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (222316515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (889266061284 : Int) = (1 : Int) * 1099511627776 * (222316515321 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082F01LogUp - q11EdgeS004G025082F01LogDown) / q11EdgeS004G025082F01LogDown) = N3.frac (1) (889266061284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2591625591775950619935945730044131879893704839309728888672013771765948863089867799656555510121888988963743056932243588026865487847102847008112640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-67502261971395542257617863668189231161926183422124698410091323144483339209445043669639467871826359775708666145756469567095710510152 : Int) * 56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 - (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * 318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125) * (2591625591775950619935945730044131879893704839309728888672013771765948863089867799656555510121888988963743056932243588026865487847102847008112640000000000 : Int) = (-550007516208053293126870319658682918953377423030624311747875438956144339476078430778166491820755550979650934908154841355891567808841879356393475313430141 : Int) * 318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 * 56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) = N3.frac (-550007516208053293126870319658682918953377423030624311747875438956144339476078430778166491820755550979650934908154841355891567808841879356393475313430141) (2591625591775950619935945730044131879893704839309728888672013771765948863089867799656555510121888988963743056932243588026865487847102847008112640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2591625591775950619935945730044131879893704839309728888672013771765948863089867799656555510121888988963743056932243588026865487847102847008112640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-550007516208053293126870319658682918953377423030624311747875438956144339476078430778166491820755550979650934908154841355891567808841879356393475313430141 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2591625591775950619935945730044131879893704839309728888672013771765948863089867799656555510121888988963743056932243588026865487847102847008112640000000000) * (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 : Int) = (323999236905173170825417067171446613064093209358294938501626530927251813919120663839386756475698215366405135496084724215496341384775510124166211243159552668747799 : Int) * 2591625591775950619935945730044131879893704839309728888672013771765948863089867799656555510121888988963743056932243588026865487847102847008112640000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogK : Rat) * L2.lo)) = N3.frac (323999236905173170825417067171446613064093209358294938501626530927251813919120663839386756475698215366405135496084724215496341384775510124166211243159552668747799) (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-67502261971395542257617863668189231161926183422124698410091323144483339209445043669639467871826359775708666145756469567095710510152 : Int) * 56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 + (23370559888853193995143147063324373074261088224978574246772053569162539505719410201535838979878399023460475856452871693708103594532414974183 : Int) * 318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125) * (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 : Int) = (-2750037581029469266965701422667658460823631254792812935979437093478713008631439060639190091590668197289550854191935466933776612321716252921293400849078159 : Int) * 318069452639991283617648476952649724049287745124343137127758485396740020156730949743228172073312583048472153330223680119898486328125 * 56095792029782480950994496321301555841855083101942183737489475579349542491122679646245790262378549544669763137061549524391027875478416601907200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) = N3.frac (-2750037581029469266965701422667658460823631254792812935979437093478713008631439060639190091590668197289550854191935466933776612321716252921293400849078159) (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (889266061284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2750037581029469266965701422667658460823631254792812935979437093478713008631439060639190091590668197289550854191935466933776612321716252921293400849078159 : Int) * 889266061284 + (1 : Int) * 12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000) * (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 : Int) = (-2750037581014897556064950666135787945869648958202571703367142296385958170566740479608922995874207561593329648233765100199696524913932473106688600849078159 : Int) * 12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 * 889266061284 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogUp - q11EdgeS004G025082F01LogDown) / q11EdgeS004G025082F01LogDown)) = N3.frac (-2750037581014897556064950666135787945869648958202571703367142296385958170566740479608922995874207561593329648233765100199696524913932473106688600849078159) (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2750037581014897556064950666135787945869648958202571703367142296385958170566740479608922995874207561593329648233765100199696524913932473106688600849078159 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000) * (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 : Int) = (323999236905420914083436925022942176162686540135164396440787751583315857909228983660844065464871726590018964954184791465096304033886074532719102702876492150585321 : Int) * 12958127958879753099679728650220659399468524196548644443360068858829744315449338998282777550609444944818715284661217940134327439235514235040563200000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogUp - q11EdgeS004G025082F01LogDown) / q11EdgeS004G025082F01LogDown)) + ((q11EdgeS004G025082F01LogK : Rat) * L2.hi)) = N3.frac (323999236905420914083436925022942176162686540135164396440787751583315857909228983660844065464871726590018964954184791465096304033886074532719102702876492150585321) (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2815149779398 : Int) * 126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 ≤ (323999236905173170825417067171446613064093209358294938501626530927251813919120663839386756475698215366405135496084724215496341384775510124166211243159552668747799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99421295237019620616955289838707787769191449776018300709981430793522879493635973070391684927445772170733087074834526671371442861877802048968300098897402107265024 rfl
  have hInt115 : (323999236905173170825417067171446613064093209358294938501626530927251813919120663839386756475698215366405135496084724215496341384775510124166211243159552668747799 : Int) * 1099511627776 < ((2815149779398 : Int)+1) * 126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27122923111415468247104560261103339178743356830902055182206741655986342336923978084713564590224588618512179376935179775252848536906516652599699901102597892734975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogK : Rat) * L2.lo))) = N3.frac (2815149779398) 1099511627776 := root129_rdn_cert (2815149779398 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2815149779401 : Int)-1) * 126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 < (323999236905420914083436925022942176162686540135164396440787751583315857909228983660844065464871726590018964954184791465096304033886074532719102702876492150585321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118729451436092915718856248215157032206658184708097688569696738763773205283447569938945672269152207292707484074017330930480651510389550110653161974953203881476095 rfl
  have hInt119 : (323999236905420914083436925022942176162686540135164396440787751583315857909228983660844065464871726590018964954184791465096304033886074532719102702876492150585321 : Int) * 1099511627776 ≤ (2815149779401 : Int) * 126544218348435088864059850099811126947934806606920355892188172449509221830559951155105249517670360789245266451769706446624291398784318701568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7814766912342173145203601884654094741276621898822667322491433685736016547112381216159577248518153496537782377752375516143639888394768590914838025046796118523904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogUp - q11EdgeS004G025082F01LogDown) / q11EdgeS004G025082F01LogDown)) + ((q11EdgeS004G025082F01LogK : Rat) * L2.hi))) = N3.frac (2815149779401) 1099511627776 := root129_rup_cert (2815149779401 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082F01LogPositive.lo = N3.frac (1407574889699) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G025082F01LogPositive.hi = N3.frac (2815149779401) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2815149779398 : Int) * 549755813888 = (1407574889699 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogK : Rat) * L2.lo))) = q11EdgeS004G025082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2815149779401 : Int) * 1099511627776 = (2815149779401 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082F01LogY * q11EdgeS004G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F01LogY) * q11EdgeS004G025082F01LogP6) / ((1 : Rat) - (q11EdgeS004G025082F01LogY ^ 2))))) + ((q11EdgeS004G025082F01LogUp - q11EdgeS004G025082F01LogDown) / q11EdgeS004G025082F01LogDown)) + ((q11EdgeS004G025082F01LogK : Rat) * L2.hi))) = q11EdgeS004G025082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082F01LogValue : QI := ⟨((1407574889699 : Rat) / 549755813888), ((2815149779401 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F01LogValue_exact : logI q11EdgeS004G025082F01LogArgument = q11EdgeS004G025082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082F01LogArgument q11EdgeS004G025082F01LogK q11EdgeS004G025082F01LogPositive q11EdgeS004G025082F01LogValue q11EdgeS004G025082F01LogK_exact q11EdgeS004G025082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F01LogArgument = N3.frac (458165770618308662489695188454089089626800281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (458165770618308662489695188454089089626800281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458165770618308662489695188454089089626800280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F01LogPositive.lo = N3.frac (1407574889699) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G025082F01LogPositive.hi = N3.frac (2815149779401) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082F01LogValue.lo = N3.frac (1407574889699) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G025082F01LogValue.hi = N3.frac (2815149779401) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1407574889699 : Int) * 549755813888 = (1407574889699 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G025082F01LogPositive.lo = q11EdgeS004G025082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2815149779401 : Int) * 1099511627776 = (2815149779401 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082F01LogPositive.hi = q11EdgeS004G025082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082F01AtanMagnitude : Rat := ((20814650595135456643909 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082F01AtanReduced : Rat := ((4991602069550000000000 : Rat) / 20814650595135456643909)
def q11EdgeS004G025082F01AtanRatio : Rat := ((-848242316935456643909 : Rat) / 88250204450091826575636)
def q11EdgeS004G025082F01AtanDown : Rat := ((-2642068357 : Rat) / 274877906944)
def q11EdgeS004G025082F01AtanUp : Rat := ((-10568273427 : Rat) / 1099511627776)
def q11EdgeS004G025082F01AtanIndex : Nat := 1
theorem q11EdgeS004G025082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082F01AtanArgument = q11EdgeS004G025082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082F01AtanArgument = N3.frac (20814650595135456643909) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (20814650595135456643909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20814650595135456643909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082F01AtanMagnitude = N3.frac (20814650595135456643909) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20814650595135456643909 : Int) * 4991602069550000000000 = (20814650595135456643909 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082F01AtanArgument = q11EdgeS004G025082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082F01AtanMagnitude = q11EdgeS004G025082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G025082F01AtanMagnitude = N3.frac (20814650595135456643909) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (20814650595135456643909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15823048525585456643908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (20814650595135456643909 : Int) = (4991602069550000000000 : Int) * 1 * (20814650595135456643909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082F01AtanMagnitude) = N3.frac (4991602069550000000000) (20814650595135456643909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082F01AtanReduced = N3.frac (4991602069550000000000) (20814650595135456643909) := rfl
  have hInt14 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 20814650595135456643909 = (4991602069550000000000 : Int) * 20814650595135456643909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082F01AtanMagnitude) = q11EdgeS004G025082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082F01AtanIndex_exact : atIdx q11EdgeS004G025082F01AtanReduced = q11EdgeS004G025082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G025082F01AtanReduced = N3.frac (4991602069550000000000) (20814650595135456643909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20814650595135456643909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20814650595135456643908 rfl
  have hInt12 : (1 : Int) * 20814650595135456643909 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19118165961264543356091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20814650595135456643909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20814650595135456643908 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4991602069550000000000 : Int) * 8 < (3 : Int) * 20814650595135456643909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22511135229006369931726 rfl
  have hBridge25 : q11EdgeS004G025082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G025082F01AtanIndex]
theorem q11EdgeS004G025082F01AtanRatio_exact : (q11EdgeS004G025082F01AtanReduced - (q11EdgeS004G025082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082F01AtanReduced * ((q11EdgeS004G025082F01AtanIndex : Rat) / 4)) = q11EdgeS004G025082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G025082F01AtanReduced = N3.frac (4991602069550000000000) (20814650595135456643909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G025082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G025082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83258602380541826575636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 4 - (1 : Int) * 20814650595135456643909) * (83258602380541826575636 : Int) = (-848242316935456643909 : Int) * 20814650595135456643909 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082F01AtanReduced - ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-848242316935456643909) (83258602380541826575636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (20814650595135456643909 : Int) = (1247900517387500000000 : Int) * 20814650595135456643909 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082F01AtanReduced * ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247900517387500000000) (20814650595135456643909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20814650595135456643909 + (1247900517387500000000 : Int) * 1) * (20814650595135456643909 : Int) = (22062551112522956643909 : Int) * 1 * 20814650595135456643909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082F01AtanReduced * ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22062551112522956643909) (20814650595135456643909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (83258602380541826575636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20814650595135456643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88250204450091826575636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22062551112522956643909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-848242316935456643909 : Int) * 20814650595135456643909 * (88250204450091826575636 : Int) = (-848242316935456643909 : Int) * 83258602380541826575636 * (22062551112522956643909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082F01AtanReduced - ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F01AtanReduced * ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-848242316935456643909) (88250204450091826575636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082F01AtanRatio = N3.frac (-848242316935456643909) (88250204450091826575636) := rfl
  have hInt35 : (88250204450091826575636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (88250204450091826575636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-848242316935456643909 : Int) * 88250204450091826575636 = (-848242316935456643909 : Int) * 88250204450091826575636 := rfl
  have hBridge38 : ((q11EdgeS004G025082F01AtanReduced - ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F01AtanReduced * ((q11EdgeS004G025082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082F01AtanDown_exact : rdn q11EdgeS004G025082F01AtanRatio = q11EdgeS004G025082F01AtanDown := by
  have hBridge1 : q11EdgeS004G025082F01AtanRatio = N3.frac (-848242316935456643909) (88250204450091826575636) := rfl
  have hInt2 : 0 < (88250204450091826575636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-10568273428 : Int) * 88250204450091826575636 ≤ (-848242316935456643909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63283176485019585383824 rfl
  have hInt4 : (-848242316935456643909 : Int) * 1099511627776 < ((-10568273428 : Int)+1) * 88250204450091826575636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24967027965072241191811 rfl
  have hBridge5 : (rdn q11EdgeS004G025082F01AtanRatio) = N3.frac (-10568273428) 1099511627776 := root129_rdn_cert (-10568273428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-10568273428 : Int) * 274877906944 = (-2642068357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082F01AtanRatio) = q11EdgeS004G025082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082F01AtanUp_exact : rup q11EdgeS004G025082F01AtanRatio = q11EdgeS004G025082F01AtanUp := by
  have hBridge1 : q11EdgeS004G025082F01AtanRatio = N3.frac (-848242316935456643909) (88250204450091826575636) := rfl
  have hInt2 : 0 < (88250204450091826575636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-10568273427 : Int)-1) * 88250204450091826575636 < (-848242316935456643909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63283176485019585383823 rfl
  have hInt4 : (-848242316935456643909 : Int) * 1099511627776 ≤ (-10568273427 : Int) * 88250204450091826575636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24967027965072241191812 rfl
  have hBridge5 : (rup q11EdgeS004G025082F01AtanRatio) = N3.frac (-10568273427) 1099511627776 := root129_rup_cert (-10568273427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F01AtanUp = N3.frac (-10568273427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-10568273427 : Int) * 1099511627776 = (-10568273427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082F01AtanRatio) = q11EdgeS004G025082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082F01AtanH0 : Rat := ((8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G025082F01AtanH1 : Rat := ((37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G025082F01AtanH2 : Rat := ((298912163444527945742641911964685360248719492278021193849353848150729453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G025082F01AtanH3 : Rat := ((565149476996361066834112062602116217797439833039 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G025082F01AtanH4 : Rat := ((831073676258230011495455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G025082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F01AtanP1 : Rat := ((6980525203060679449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G025082F01AtanP2 : Rat := ((48727732110565340055100988289530943601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G025082F01AtanP3 : Rat := ((340145162085790510768386569378319770463916266129158755849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G025082F01AtanP4 : Rat := ((2374391876639020529612346802114923463165419214013804861802922878485442847201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G025082F01AtanP5 : Rat := ((16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G025082F01AtanP6 : Rat := ((115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G025082F01AtanH6_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 6 0 = q11EdgeS004G025082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082F01AtanH5_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 5 1 = q11EdgeS004G025082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6980525203060679449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH6)) = q11EdgeS004G025082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F01AtanDown ^ 2) 5 0 q11EdgeS004G025082F01AtanH6 q11EdgeS004G025082F01AtanH5 q11EdgeS004G025082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc1affce0145b4de : q11EdgeS004G025082F01AtanH4 = N3.frac (831073676258230011495455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanH4_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 4 2 = q11EdgeS004G025082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH4 = N3.frac (831073676258230011495455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc1affce0145b4de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6980525203060679449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-6980525203060679449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH5) = N3.frac (-6980525203060679449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-6980525203060679449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831073676258230011495455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH5)) = N3.frac (831073676258230011495455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831073676258230011495455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831073676258230011495455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH5)) = q11EdgeS004G025082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F01AtanDown ^ 2) 4 1 q11EdgeS004G025082F01AtanH5 q11EdgeS004G025082F01AtanH4 q11EdgeS004G025082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a57ff3e40edae57c : q11EdgeS004G025082F01AtanH3 = N3.frac (565149476996361066834112062602116217797439833039) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanH3_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 3 3 = q11EdgeS004G025082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH3 = N3.frac (565149476996361066834112062602116217797439833039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a57ff3e40edae57c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F01AtanH4 = N3.frac (831073676258230011495455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc1affce0145b4de
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6980525203060679449 : Int) * (831073676258230011495455 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-5801330742720866424168757126265172875404295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH4) = N3.frac (-5801330742720866424168757126265172875404295) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-5801330742720866424168757126265172875404295 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565149476996361066834112062602116217797439833039 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH4)) = N3.frac (565149476996361066834112062602116217797439833039) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565149476996361066834112062602116217797439833039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565149476996361066834112062602116217797439833039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH4)) = q11EdgeS004G025082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F01AtanDown ^ 2) 3 2 q11EdgeS004G025082F01AtanH4 q11EdgeS004G025082F01AtanH3 q11EdgeS004G025082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_571a19fba160264c : q11EdgeS004G025082F01AtanH2 = N3.frac (298912163444527945742641911964685360248719492278021193849353848150729453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanH2_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 2 4 = q11EdgeS004G025082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH2 = N3.frac (298912163444527945742641911964685360248719492278021193849353848150729453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_571a19fba160264c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F01AtanH3 = N3.frac (565149476996361066834112062602116217797439833039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a57ff3e40edae57c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6980525203060679449 : Int) * (565149476996361066834112062602116217797439833039 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-3945040167669660125190264037660932113833015821734764224596458515511 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH3) = N3.frac (-3945040167669660125190264037660932113833015821734764224596458515511) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-3945040167669660125190264037660932113833015821734764224596458515511 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298912163444527945742641911964685360248719492278021193849353848150729453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH3)) = N3.frac (298912163444527945742641911964685360248719492278021193849353848150729453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298912163444527945742641911964685360248719492278021193849353848150729453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298912163444527945742641911964685360248719492278021193849353848150729453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH3)) = q11EdgeS004G025082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F01AtanDown ^ 2) 2 3 q11EdgeS004G025082F01AtanH3 q11EdgeS004G025082F01AtanH2 q11EdgeS004G025082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2c8dda860ffddb6 : q11EdgeS004G025082F01AtanH1 = N3.frac (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanH1_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 1 5 = q11EdgeS004G025082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH1 = N3.frac (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e2c8dda860ffddb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F01AtanH2 = N3.frac (298912163444527945742641911964685360248719492278021193849353848150729453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_571a19fba160264c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6980525203060679449 : Int) * (298912163444527945742641911964685360248719492278021193849353848150729453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-2086563890425920443071540316086358810203644379442349628380553203134302870012719891156111397 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH2) = N3.frac (-2086563890425920443071540316086358810203644379442349628380553203134302870012719891156111397) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-2086563890425920443071540316086358810203644379442349628380553203134302870012719891156111397 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH2)) = N3.frac (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH2)) = q11EdgeS004G025082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F01AtanDown ^ 2) 1 4 q11EdgeS004G025082F01AtanH2 q11EdgeS004G025082F01AtanH1 q11EdgeS004G025082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_723c9770302e0270 : q11EdgeS004G025082F01AtanH0 = N3.frac (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanH0_exact : hsum (-q11EdgeS004G025082F01AtanDown ^ 2) 0 6 = q11EdgeS004G025082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge8 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (-6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F01AtanH0 = N3.frac (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_723c9770302e0270
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F01AtanH1 = N3.frac (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e2c8dda860ffddb6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6980525203060679449 : Int) * (37642338278770876953797804781489222057420932270567059562127494950865832116756449610378027397083 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-262763291057095862784224868054062671696240662288332322906277450895554265423954055883814635632316373567010900647267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH1) = N3.frac (-262763291057095862784224868054062671696240662288332322906277450895554265423954055883814635632316373567010900647267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-262763291057095862784224868054062671696240662288332322906277450895554265423954055883814635632316373567010900647267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH1)) = N3.frac (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F01AtanDown ^ 2)) * q11EdgeS004G025082F01AtanH1)) = q11EdgeS004G025082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F01AtanDown ^ 2) 0 5 q11EdgeS004G025082F01AtanH1 q11EdgeS004G025082F01AtanH0 q11EdgeS004G025082F01AtanH1_exact hBridge33
theorem q11EdgeS004G025082F01AtanP0_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f2f3467c8d1c1d6 : q11EdgeS004G025082F01AtanP1 = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanP1_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP1 = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8f2f3467c8d1c1d6
  have hBridge2 : q11EdgeS004G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge10 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6980525203060679449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01AtanP0 * (q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6980525203060679449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (6980525203060679449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F01AtanP0 * (q11EdgeS004G025082F01AtanDown ^ 2)) = q11EdgeS004G025082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01AtanDown ^ 2) 0 q11EdgeS004G025082F01AtanP0 q11EdgeS004G025082F01AtanP1 q11EdgeS004G025082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24cfa4829ad52249 : q11EdgeS004G025082F01AtanP2 = N3.frac (48727732110565340055100988289530943601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanP2_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP2 = N3.frac (48727732110565340055100988289530943601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_24cfa4829ad52249
  have hBridge2 : q11EdgeS004G025082F01AtanP1 = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8f2f3467c8d1c1d6
  have hBridge3 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge10 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6980525203060679449 : Int) * (6980525203060679449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (48727732110565340055100988289530943601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01AtanP1 * (q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (48727732110565340055100988289530943601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48727732110565340055100988289530943601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (48727732110565340055100988289530943601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F01AtanP1 * (q11EdgeS004G025082F01AtanDown ^ 2)) = q11EdgeS004G025082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01AtanDown ^ 2) 1 q11EdgeS004G025082F01AtanP1 q11EdgeS004G025082F01AtanP2 q11EdgeS004G025082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78709926547f46f2 : q11EdgeS004G025082F01AtanP3 = N3.frac (340145162085790510768386569378319770463916266129158755849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanP3_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP3 = N3.frac (340145162085790510768386569378319770463916266129158755849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78709926547f46f2
  have hBridge2 : q11EdgeS004G025082F01AtanP2 = N3.frac (48727732110565340055100988289530943601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_24cfa4829ad52249
  have hBridge3 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge10 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48727732110565340055100988289530943601 : Int) * (6980525203060679449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (340145162085790510768386569378319770463916266129158755849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01AtanP2 * (q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (340145162085790510768386569378319770463916266129158755849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340145162085790510768386569378319770463916266129158755849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (340145162085790510768386569378319770463916266129158755849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F01AtanP2 * (q11EdgeS004G025082F01AtanDown ^ 2)) = q11EdgeS004G025082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01AtanDown ^ 2) 2 q11EdgeS004G025082F01AtanP2 q11EdgeS004G025082F01AtanP3 q11EdgeS004G025082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53c60158bb3cc5e8 : q11EdgeS004G025082F01AtanP4 = N3.frac (2374391876639020529612346802114923463165419214013804861802922878485442847201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanP4_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP4 = N3.frac (2374391876639020529612346802114923463165419214013804861802922878485442847201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_53c60158bb3cc5e8
  have hBridge2 : q11EdgeS004G025082F01AtanP3 = N3.frac (340145162085790510768386569378319770463916266129158755849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78709926547f46f2
  have hBridge3 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge10 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340145162085790510768386569378319770463916266129158755849 : Int) * (6980525203060679449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2374391876639020529612346802114923463165419214013804861802922878485442847201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01AtanP3 * (q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (2374391876639020529612346802114923463165419214013804861802922878485442847201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2374391876639020529612346802114923463165419214013804861802922878485442847201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2374391876639020529612346802114923463165419214013804861802922878485442847201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F01AtanP3 * (q11EdgeS004G025082F01AtanDown ^ 2)) = q11EdgeS004G025082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01AtanDown ^ 2) 3 q11EdgeS004G025082F01AtanP3 q11EdgeS004G025082F01AtanP4 q11EdgeS004G025082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_85d8a386a96903d1 : q11EdgeS004G025082F01AtanP5 = N3.frac (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanP5_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP5 = N3.frac (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_85d8a386a96903d1
  have hBridge2 : q11EdgeS004G025082F01AtanP4 = N3.frac (2374391876639020529612346802114923463165419214013804861802922878485442847201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_53c60158bb3cc5e8
  have hBridge3 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge10 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2374391876639020529612346802114923463165419214013804861802922878485442847201 : Int) * (6980525203060679449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01AtanP4 * (q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F01AtanP4 * (q11EdgeS004G025082F01AtanDown ^ 2)) = q11EdgeS004G025082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01AtanDown ^ 2) 4 q11EdgeS004G025082F01AtanP4 q11EdgeS004G025082F01AtanP5 q11EdgeS004G025082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c25af0dbeb4fd905 : q11EdgeS004G025082F01AtanP6 = N3.frac (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanP6_exact : (q11EdgeS004G025082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G025082F01AtanP6 = N3.frac (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c25af0dbeb4fd905
  have hBridge2 : q11EdgeS004G025082F01AtanP5 = N3.frac (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_85d8a386a96903d1
  have hBridge3 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2642068357 : Int) * (-2642068357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6980525203060679449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F01AtanDown ^ 2) = (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanDown) := pow_two q11EdgeS004G025082F01AtanDown
  have hBridge10 : (q11EdgeS004G025082F01AtanDown ^ 2) = N3.frac (6980525203060679449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16574502336821226530977926409776242324591496571905865061499605929740662770358649133292147872249 : Int) * (6980525203060679449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F01AtanP5 * (q11EdgeS004G025082F01AtanDown ^ 2)) = N3.frac (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F01AtanP5 * (q11EdgeS004G025082F01AtanDown ^ 2)) = q11EdgeS004G025082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F01AtanDown ^ 2) 5 q11EdgeS004G025082F01AtanP5 q11EdgeS004G025082F01AtanP6 q11EdgeS004G025082F01AtanP5_exact hBridge19
def q11EdgeS004G025082F01AtanSeries : QI := ⟨((-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853 : Rat) / (45045 * 2 ^ 494)), ((-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G025082F01AtanShifted : QI := ⟨((51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G025082F01AtanPositive : QI := ⟨((293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G025082F01AtanValue : QI := ⟨((1468319885503 : Rat) / 1099511627776), ((1468319885505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b4ae8358c7072068 : q11EdgeS004G025082F01AtanSeries.lo = N3.frac (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ffea2c39489b8ab : q11EdgeS004G025082F01AtanSeries.hi = N3.frac (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanSeries_exact : atser q11EdgeS004G025082F01AtanRatio = q11EdgeS004G025082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082F01AtanRatio q11EdgeS004G025082F01AtanDown q11EdgeS004G025082F01AtanUp q11EdgeS004G025082F01AtanH0 q11EdgeS004G025082F01AtanP6 q11EdgeS004G025082F01AtanSeries
    q11EdgeS004G025082F01AtanDown_exact q11EdgeS004G025082F01AtanUp_exact q11EdgeS004G025082F01AtanH0_exact q11EdgeS004G025082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F01AtanDown = N3.frac (-2642068357) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G025082F01AtanUp = N3.frac (-10568273427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F01AtanH0 = N3.frac (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_723c9770302e0270
  have hBridge7 : q11EdgeS004G025082F01AtanP6 = N3.frac (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c25af0dbeb4fd905
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2642068357 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642068356 rfl
  have hBridge11 : q11EdgeS004G025082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-2642068357 : Int) * (8532734203615622308546395396819297301990884795097884961704646012906068566874440718978518221187882227088618363250172573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-22544067038064430692273721944346723848565589819560550574946002010585337373811298215685472354948430584033526812392412629912572561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanH0) = N3.frac (-22544067038064430692273721944346723848565589819560550574946002010585337373811298215685472354948430584033526812392412629912572561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082F01AtanDown) = N3.frac (2642068357) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2642068357) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2642068357 : Int) * (115698731290368698374111199977526287143154019097223683967383780938923090923946147753780120946029463880461591710801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) = N3.frac (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) / (13 : Rat)) = N3.frac (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-22544067038064430692273721944346723848565589819560550574946002010585337373811298215685472354948430584033526812392412629912572561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanH0) - (((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) / (13 : Rat))) = N3.frac (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-22544067038064430692273721944346723848565589819560550574946002010585337373811298215685472354948430584033526812392412629912572561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (305683956887328916837516549459921314396623163034148401961192907693748448186792010552309084687137351308242002012960817223957 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-22143960086169339736135993215598807832287021453959306853881973571273392790031967021986162381375477751793054885820614709229940633023257842241222126043843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanH0) + (((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) / (13 : Rat))) = N3.frac (-22143960086169339736135993215598807832287021453959306853881973571273392790031967021986162381375477751793054885820614709229940633023257842241222126043843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10568273427 : Int) * 274877906944 - (-2642068357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G025082F01AtanUp - q11EdgeS004G025082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-22143960086169339736135993215598807832287021453959306853881973571273392790031967021986162381375477751793054885820614709229940633023257842241222126043843 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanH0) + (((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F01AtanUp - q11EdgeS004G025082F01AtanDown)) = N3.frac (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082F01AtanSeries.lo = N3.frac (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4ae8358c7072068
  have hBridge53 : q11EdgeS004G025082F01AtanSeries.hi = N3.frac (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ffea2c39489b8ab
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanH0) - (((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) / (13 : Rat))) = q11EdgeS004G025082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082F01AtanDown * q11EdgeS004G025082F01AtanH0) + (((-q11EdgeS004G025082F01AtanDown) * q11EdgeS004G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F01AtanUp - q11EdgeS004G025082F01AtanDown)) = q11EdgeS004G025082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fadd77dce347c58b : q11EdgeS004G025082F01AtanShifted.lo = N3.frac (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b4ae1ad4fc017cf : q11EdgeS004G025082F01AtanShifted.hi = N3.frac (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanShifted_exact : atanS q11EdgeS004G025082F01AtanReduced = q11EdgeS004G025082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082F01AtanReduced q11EdgeS004G025082F01AtanRatio q11EdgeS004G025082F01AtanIndex q11EdgeS004G025082F01AtanSeries q11EdgeS004G025082F01AtanShifted
    q11EdgeS004G025082F01AtanIndex_exact q11EdgeS004G025082F01AtanRatio_exact q11EdgeS004G025082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082F01AtanSeries.lo = N3.frac (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4ae8358c7072068
  have hBridge9 : q11EdgeS004G025082F01AtanSeries.hi = N3.frac (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ffea2c39489b8ab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-22143960086169339736135995333988629061476415137948994611136682339871912616680392613053012699052223686261688013322571591091785199140331792059685488065853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G025082F01AtanSeries.lo) = N3.frac (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-22143960084073950914638674022971973213002850941961881247983718081649090324618085631069809776176868095511360177936803650941667993982229609898121506554563 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G025082F01AtanSeries.hi) = N3.frac (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082F01AtanShifted.lo = N3.frac (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fadd77dce347c58b
  have hBridge21 : q11EdgeS004G025082F01AtanShifted.hi = N3.frac (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b4ae1ad4fc017cf
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G025082F01AtanSeries.lo) = q11EdgeS004G025082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G025082F01AtanSeries.hi) = q11EdgeS004G025082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_db3a9d3d9d717c8f : q11EdgeS004G025082F01AtanPositive.lo = N3.frac (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_992f144a1985fb58 : q11EdgeS004G025082F01AtanPositive.hi = N3.frac (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F01AtanPositive_exact : atanP q11EdgeS004G025082F01AtanMagnitude = q11EdgeS004G025082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082F01AtanMagnitude q11EdgeS004G025082F01AtanReduced q11EdgeS004G025082F01AtanShifted q11EdgeS004G025082F01AtanPositive
    q11EdgeS004G025082F01AtanReduced_exact q11EdgeS004G025082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F01AtanMagnitude = N3.frac (20814650595135456643909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (20814650595135456643909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15823048525585456643908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082F01AtanShifted.lo = N3.frac (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fadd77dce347c58b
  have hBridge24 : q11EdgeS004G025082F01AtanShifted.hi = N3.frac (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b4ae1ad4fc017cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (51714272825038830777310249384510335624904644643981610315904770608309792182694044917186369521574431521426586737313893537137897557283646594730423889538570771739195405997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F01AtanShifted.hi) = N3.frac (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (51714272824838998926676138928147329099608975254718258066543215338272319437548876961134087544662827283188468470131886323176816525569012852076755251280975806251216996691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F01AtanShifted.lo) = N3.frac (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082F01AtanPositive.lo = N3.frac (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db3a9d3d9d717c8f
  have hBridge46 : q11EdgeS004G025082F01AtanPositive.hi = N3.frac (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_992f144a1985fb58
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F01AtanShifted.hi) = q11EdgeS004G025082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F01AtanShifted.lo) = q11EdgeS004G025082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082F01AtanValue_exact : atanI q11EdgeS004G025082F01AtanArgument = q11EdgeS004G025082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082F01AtanArgument q11EdgeS004G025082F01AtanMagnitude q11EdgeS004G025082F01AtanPositive q11EdgeS004G025082F01AtanValue
    q11EdgeS004G025082F01AtanMagnitude_exact q11EdgeS004G025082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F01AtanArgument = N3.frac (20814650595135456643909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (20814650595135456643909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20814650595135456643909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F01AtanPositive.lo = N3.frac (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db3a9d3d9d717c8f
  have hBridge10 : q11EdgeS004G025082F01AtanPositive.hi = N3.frac (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_992f144a1985fb58
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1468319885503 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142989397328859499089947002576295383164519709804318486540321024548010278116155999359853333569415244140906878730136441785793828061602888473146154491317645503177601056768 rfl
  have hInt13 : (293417079397828433522871744872841397477438330703238192985903204068070024858832714537549832654339131126373215476561356897890017912418419817943522907990514866537812527443 : Int) * 1099511627776 < ((1468319885503 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76728045560177797882840571198756454714301545408718428288508233649372331219994535575020398325108186860490627695431935289714693914137019045012972036682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G025082F01AtanPositive.lo) = N3.frac (1468319885503) 1099511627776 := root129_rdn_cert (1468319885503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1468319885505 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142989399019932904191159522879018627246547341453892330202553384281542140024858573287730674063666586901854934386485952707500261112067954526244843348381535917718963748863 rfl
  have hInt17 : (293417079398028265374604442543649590487597937961376804424658865614172682178122028784589027677931488039285702403215981266858086476260895445974734156126809369616586569389 : Int) * 1099511627776 ≤ (1468319885505 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76728043869104392781628050896033210632273913759144584626275873915840469311291961647143057830856844099542572039082424368008260863671952991914283179618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G025082F01AtanPositive.hi) = N3.frac (1468319885505) 1099511627776 := root129_rup_cert (1468319885505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082F01AtanValue.lo = N3.frac (1468319885503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G025082F01AtanValue.hi = N3.frac (1468319885505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1468319885503 : Int) * 1099511627776 = (1468319885503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082F01AtanPositive.lo) = q11EdgeS004G025082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1468319885505 : Int) * 1099511627776 = (1468319885505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082F01AtanPositive.hi) = q11EdgeS004G025082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082F01 : EV := ⟨⟨((2309397480155 : Rat) / 1099511627776), ((2309397480163 : Rat) / 1099511627776)⟩, ⟨((1407574889699 : Rat) / 1099511627776), ((2815149779401 : Rat) / 2199023255552)⟩, ⟨((1468319885503 : Rat) / 1099511627776), ((1468319885505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082F01AtU_exact : edge q11EdgeS004G025082F01U q11EdgeS004G025082Y = q11EdgeS004G025082F01 := by
  refine q11Edge082_exact q11EdgeS004G025082F01U q11EdgeS004G025082Y q11EdgeS004G025082F01LogArgument q11EdgeS004G025082F01AtanArgument q11EdgeS004G025082F01LogValue q11EdgeS004G025082F01AtanValue q11EdgeS004G025082F01
    q11EdgeS004G025082F01LogArgument_exact q11EdgeS004G025082F01AtanArgument_exact q11EdgeS004G025082F01LogValue_exact q11EdgeS004G025082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F01U = N3.frac (20814650595135456643909) (5950252330075164205000) := rfl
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
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (20814650595135456643909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20814650595135456643909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082F01LogValue.lo = N3.frac (1407574889699) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G025082F01LogValue.hi = N3.frac (2815149779401) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1407574889699 : Int) * (1099511627776 : Int) = (1407574889699 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) = N3.frac (1407574889699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2815149779401 : Int) * (2199023255552 : Int) = (2815149779401 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) = N3.frac (2815149779401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082F01AtanValue.lo = N3.frac (1468319885503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082F01AtanValue.hi = N3.frac (1468319885505) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1407574889699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (308063261923 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) - (1 : Rat)) = N3.frac (308063261923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20814650595135456643909 : Int) * (308063261923 : Int) * (6542371625118880635470038958080000 : Int) = (6412229158124942009756748809577007 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) - (1 : Rat))) = N3.frac (6412229158124942009756748809577007) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (1468319885503 : Int) * (10222455664248250992921935872 : Int) = (11451982155059677879271328125 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.lo) = N3.frac (11451982155059677879271328125) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6412229158124942009756748809577007 : Int) * 10222455664248250992921935872 + (11451982155059677879271328125 : Int) * 6542371625118880635470038958080000) * (6542371625118880635470038958080000 : Int) = (13741497737363135852490398809577007 : Int) * 6542371625118880635470038958080000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.lo)) = N3.frac (13741497737363135852490398809577007) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2815149779401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (616126523849 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) - (1 : Rat)) = N3.frac (616126523849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20814650595135456643909 : Int) * (616126523849 : Int) * (13084743250237761270940077916160000 : Int) = (12824458316312327971298903989085741 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) - (1 : Rat))) = N3.frac (12824458316312327971298903989085741) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (1468319885505 : Int) * (10222455664248250992921935872 : Int) = (11451982155075276635738671875 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.hi) = N3.frac (11451982155075276635738671875) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12824458316312327971298903989085741 : Int) * 10222455664248250992921935872 + (11451982155075276635738671875 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (27482995474808682065044403989085741 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.hi)) = N3.frac (27482995474808682065044403989085741) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6542371625118880635470038958080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2309397480155 : Int) * 6542371625118880635470038958080000 ≤ (13741497737363135852490398809577007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247193318810734739793947689746432 rfl
  have hInt80 : (13741497737363135852490398809577007 : Int) * 1099511627776 < ((2309397480155 : Int)+1) * 6542371625118880635470038958080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5295178306308145895676091268333567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.lo))) = N3.frac (2309397480155) 1099511627776 := root129_rdn_cert (2309397480155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2309397480163 : Int)-1) * 13084743250237761270940077916160000 < (27482995474808682065044403989085741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512333025099243283562925723222015 rfl
  have hInt84 : (27482995474808682065044403989085741 : Int) * 1099511627776 ≤ (2309397480163 : Int) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11572410225138517987377152192937984 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.hi))) = N3.frac (2309397480163) 1099511627776 := root129_rup_cert (2309397480163 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082F01.g.lo = N3.frac (2309397480155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2309397480155 : Int) * 1099511627776 = (2309397480155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.lo))) = q11EdgeS004G025082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082F01.g.hi = N3.frac (2309397480163) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2309397480163 : Int) * 1099511627776 = (2309397480163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F01AtanValue.hi))) = q11EdgeS004G025082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082F01.l.lo = N3.frac (1407574889699) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1407574889699 : Int) * 1099511627776 = (1407574889699 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.lo) = q11EdgeS004G025082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082F01.l.hi = N3.frac (2815149779401) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2815149779401 : Int) * 2199023255552 = (2815149779401 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F01LogValue.hi) = q11EdgeS004G025082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082F01.a.lo = N3.frac (1468319885503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1468319885503 : Int) * 1099511627776 = (1468319885503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082F01AtanValue.lo = q11EdgeS004G025082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082F01.a.hi = N3.frac (1468319885505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1468319885505 : Int) * 1099511627776 = (1468319885505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082F01AtanValue.hi = q11EdgeS004G025082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082F01_exact : edge (q11EdgeS004G025082X + frequencyEdge 1) q11EdgeS004G025082Y = q11EdgeS004G025082F01 := by
  rw [q11EdgeS004G025082F01U_exact]
  exact q11EdgeS004G025082F01AtU_exact

end Li2Lean.P0.Q11Data
end
