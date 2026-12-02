/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082F01U : Rat := ((1221241763947921517861 : Rat) / 312864323564914445000)
def q11EdgeS001G004082F01LogArgument : Rat := ((1492028492637745811535118711909902142015321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082F01AtanArgument : Rat := ((1221241763947921517861 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082F01U_exact : q11EdgeS001G004082X + frequencyEdge 1 = q11EdgeS001G004082F01U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 2 + (3 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (1221241763947921517861 : Int) * 312864323564914445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G004082X + frequencyEdge 1) = N3.frac (1221241763947921517861) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082F01U = N3.frac (1221241763947921517861) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221241763947921517861 : Int) * 312864323564914445000 = (1221241763947921517861 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X + frequencyEdge 1) = q11EdgeS001G004082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082F01LogArgument_exact : q11EdgeS001G004082F01U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082F01LogArgument := by
  have hBridge1 : q11EdgeS001G004082F01U = N3.frac (1221241763947921517861) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221241763947921517861 : Int) * (1221241763947921517861 : Int) * (97884084959731480094819800169658025000000 : Int) = (1491431446010630861214962461909902142015321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082F01U * q11EdgeS001G004082F01U) = N3.frac (1491431446010630861214962461909902142015321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01U ^ 2) = (q11EdgeS001G004082F01U * q11EdgeS001G004082F01U) := pow_two q11EdgeS001G004082F01U
  have hBridge8 : (q11EdgeS001G004082F01U ^ 2) = N3.frac (1491431446010630861214962461909902142015321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1491431446010630861214962461909902142015321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (1492028492637745811535118711909902142015321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082F01U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (1492028492637745811535118711909902142015321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082F01LogArgument = N3.frac (1492028492637745811535118711909902142015321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1492028492637745811535118711909902142015321 : Int) * 97884084959731480094819800169658025000000 = (1492028492637745811535118711909902142015321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082F01U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082F01AtanArgument_exact : q11EdgeS001G004082F01U / q11EdgeS001G004082Y = q11EdgeS001G004082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G004082F01U = N3.frac (1221241763947921517861) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221241763947921517861 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (1221241763947921517861 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082F01U / q11EdgeS001G004082Y) = N3.frac (1221241763947921517861) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082F01AtanArgument = N3.frac (1221241763947921517861) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221241763947921517861 : Int) * 24434537587500000000 = (1221241763947921517861 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082F01U / q11EdgeS001G004082Y) = q11EdgeS001G004082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082F01LogK : Int := 4
def q11EdgeS001G004082F01LogDown : Rat := ((1047477915653 : Rat) / 1099511627776)
def q11EdgeS001G004082F01LogUp : Rat := ((523738957827 : Rat) / 549755813888)
def q11EdgeS001G004082F01LogY : Rat := ((-52033712123 : Rat) / 2146989543429)
theorem q11EdgeS001G004082F01LogK_exact : logRed q11EdgeS001G004082F01LogArgument = q11EdgeS001G004082F01LogK := by
  have hBridge1 : q11EdgeS001G004082F01LogArgument = N3.frac (1492028492637745811535118711909902142015321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-27096566807791108370751127690335151520919 : Int) * 1492028492637745811535118711909902142015321 + (413027814956012124443109846546656164582438 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082F01LogArgument.num = (1492028492637745811535118711909902142015321 : Int) ∧ q11EdgeS001G004082F01LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-27096566807791108370751127690335151520919) (413027814956012124443109846546656164582438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1492028492637745811535118711909902142015321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1492028492637745811535118711909902142015321 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1492028492637745811535118711909902142015321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566145359355703681517116802714528400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1492028492637745811535118711909902142015321 : Int) * 1 * (1566145359355703681517116802714528400000000 : Int) = (1492028492637745811535118711909902142015321 : Int) * 97884084959731480094819800169658025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082F01LogArgument / pow2z (4 : Int)) = N3.frac (1492028492637745811535118711909902142015321) (1566145359355703681517116802714528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1566145359355703681517116802714528400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566145359355703681517116802714528399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1492028492637745811535118711909902142015321 : Int) * 3 ≤ (4 : Int) * 1566145359355703681517116802714528400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1788495959509577291463111075128407173954037 rfl
  have hBridge42 : (q11EdgeS001G004082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1566145359355703681517116802714528400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566145359355703681517116802714528399999999 rfl
  have hInt45 : (2 : Int) * 1566145359355703681517116802714528400000000 ≤ (1492028492637745811535118711909902142015321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1343794759201830071571122530300649626045963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G004082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1492028492637745811535118711909902142015321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G004082F01LogDown_exact : rdn (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK) = q11EdgeS001G004082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogArgument = N3.frac (1492028492637745811535118711909902142015321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566145359355703681517116802714528400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1492028492637745811535118711909902142015321 : Int) * 1 * (1566145359355703681517116802714528400000000 : Int) = (1492028492637745811535118711909902142015321 : Int) * 97884084959731480094819800169658025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK) = N3.frac (1492028492637745811535118711909902142015321) (1566145359355703681517116802714528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1566145359355703681517116802714528400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047477915653 : Int) * 1566145359355703681517116802714528400000000 ≤ (1492028492637745811535118711909902142015321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 768373807656442971895081207261668641156096 rfl
  have hInt18 : (1492028492637745811535118711909902142015321 : Int) * 1099511627776 < ((1047477915653 : Int)+1) * 1566145359355703681517116802714528400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797771551699260709622035595452859758843903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK)) = N3.frac (1047477915653) 1099511627776 := root129_rdn_cert (1047477915653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F01LogDown = N3.frac (1047477915653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047477915653 : Int) * 1099511627776 = (1047477915653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK)) = q11EdgeS001G004082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F01LogUp_exact : rup (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK) = q11EdgeS001G004082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogArgument = N3.frac (1492028492637745811535118711909902142015321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566145359355703681517116802714528400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1492028492637745811535118711909902142015321 : Int) * 1 * (1566145359355703681517116802714528400000000 : Int) = (1492028492637745811535118711909902142015321 : Int) * 97884084959731480094819800169658025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK) = N3.frac (1492028492637745811535118711909902142015321) (1566145359355703681517116802714528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1566145359355703681517116802714528400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047477915654 : Int)-1) * 1566145359355703681517116802714528400000000 < (1492028492637745811535118711909902142015321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768373807656442971895081207261668641156095 rfl
  have hInt18 : (1492028492637745811535118711909902142015321 : Int) * 1099511627776 ≤ (1047477915654 : Int) * 1566145359355703681517116802714528400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797771551699260709622035595452859758843904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK)) = N3.frac (1047477915654) 1099511627776 := root129_rup_cert (1047477915654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F01LogUp = N3.frac (523738957827) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047477915654 : Int) * 549755813888 = (523738957827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082F01LogArgument / pow2z q11EdgeS001G004082F01LogK)) = q11EdgeS001G004082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F01LogY_exact : logCoordinate q11EdgeS001G004082F01LogDown = q11EdgeS001G004082F01LogY := by
  have hBridge1 : q11EdgeS001G004082F01LogDown = N3.frac (1047477915653) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1047477915653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-52033712123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082F01LogDown - (1 : Rat)) = N3.frac (-52033712123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1047477915653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2146989543429 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082F01LogDown + (1 : Rat)) = N3.frac (2146989543429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52033712123 : Int) * 1099511627776 * (2146989543429 : Int) = (-52033712123 : Int) * 1099511627776 * (2146989543429 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082F01LogDown - (1 : Rat)) / (q11EdgeS001G004082F01LogDown + (1 : Rat))) = N3.frac (-52033712123) (2146989543429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082F01LogDown = ((q11EdgeS001G004082F01LogDown - (1 : Rat)) / (q11EdgeS001G004082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082F01LogDown = N3.frac (-52033712123) (2146989543429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt23 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52033712123 : Int) * 2146989543429 = (-52033712123 : Int) * 2146989543429 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082F01LogDown = q11EdgeS001G004082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082F01LogH0 : Rat := ((267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604 : Rat) / 267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795)
def q11EdgeS001G004082F01LogH1 : Rat := ((19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921 : Rat) / 57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995)
def q11EdgeS001G004082F01LogH2 : Rat := ((2514961253751176478824824947977713894220360484603529109520102796351987404064 : Rat) / 12569530336267366937924531627285844569937191084063035956835528466286007608195)
def q11EdgeS001G004082F01LogH3 : Rat := ((77945240459980995218492517346625635322278115193965 : Rat) / 545367417165363608284011398675207246063846779540479)
def q11EdgeS001G004082F01LogH4 : Rat := ((1878873061492733991939356 : Rat) / 16901735031842708215952817)
def q11EdgeS001G004082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F01LogP1 : Rat := ((2707507197299237167129 : Rat) / 4609564099593465877078041)
def q11EdgeS001G004082F01LogP2 : Rat := ((7330595223427170376312861537017389078102641 : Rat) / 21248081188260919803273171376956126470020004397681)
def q11EdgeS001G004082F01LogP3 : Rat := ((19847639327916473347239996213195352413656803887950696219133287689 : Rat) / 97944392230654807308502843848980607038471618836854825637679442594436422921)
def q11EdgeS001G004082F01LogP4 : Rat := ((53737626329733245969194824803839491824648382399975566161530744994075693748720531174881 : Rat) / 451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761)
def q11EdgeS001G004082F01LogP5 : Rat := ((145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649 : Rat) / 2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201)
def q11EdgeS001G004082F01LogP6 : Rat := ((393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721 : Rat) / 9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241)
theorem q11EdgeS001G004082F01LogH6_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 6 0 = q11EdgeS001G004082F01LogH6 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082F01LogH5_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 5 1 = q11EdgeS001G004082F01LogH5 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2707507197299237167129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4609564099593465877078041 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH6)) = q11EdgeS001G004082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 5 0 q11EdgeS001G004082F01LogH6 q11EdgeS001G004082F01LogH5 q11EdgeS001G004082F01LogH6_exact hBridge32
theorem q11EdgeS001G004082F01LogH4_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 4 2 = q11EdgeS001G004082F01LogH4 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH4 = N3.frac (1878873061492733991939356) (16901735031842708215952817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50705205095528124647858451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2707507197299237167129 : Int) * (1 : Int) * (50705205095528124647858451 : Int) = (2707507197299237167129 : Int) * 4609564099593465877078041 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH5) = N3.frac (2707507197299237167129) (50705205095528124647858451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50705205095528124647858451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16901735031842708215952817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50705205095528124647858451 + (2707507197299237167129 : Int) * 9) * (16901735031842708215952817 : Int) = (1878873061492733991939356 : Int) * 9 * 50705205095528124647858451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH5)) = N3.frac (1878873061492733991939356) (16901735031842708215952817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16901735031842708215952817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16901735031842708215952817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1878873061492733991939356 : Int) * 16901735031842708215952817 = (1878873061492733991939356 : Int) * 16901735031842708215952817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH5)) = q11EdgeS001G004082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 4 1 q11EdgeS001G004082F01LogH5 q11EdgeS001G004082F01LogH4 q11EdgeS001G004082F01LogH5_exact hBridge32
theorem q11EdgeS001G004082F01LogH3_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 3 3 = q11EdgeS001G004082F01LogH3 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH3 = N3.frac (77945240459980995218492517346625635322278115193965) (545367417165363608284011398675207246063846779540479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F01LogH4 = N3.frac (1878873061492733991939356) (16901735031842708215952817) := rfl
  have hInt19 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16901735031842708215952817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77909631023623372612001628382172463723406682791497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2707507197299237167129 : Int) * (1878873061492733991939356 : Int) * (77909631023623372612001628382172463723406682791497 : Int) = (5087062336803229498698423493310228410204628924 : Int) * 4609564099593465877078041 * 16901735031842708215952817 := rfl
  have hBridge23 : ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH4) = N3.frac (5087062336803229498698423493310228410204628924) (77909631023623372612001628382172463723406682791497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77909631023623372612001628382172463723406682791497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545367417165363608284011398675207246063846779540479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77909631023623372612001628382172463723406682791497 + (5087062336803229498698423493310228410204628924 : Int) * 7) * (545367417165363608284011398675207246063846779540479 : Int) = (77945240459980995218492517346625635322278115193965 : Int) * 7 * 77909631023623372612001628382172463723406682791497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH4)) = N3.frac (77945240459980995218492517346625635322278115193965) (545367417165363608284011398675207246063846779540479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545367417165363608284011398675207246063846779540479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545367417165363608284011398675207246063846779540479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77945240459980995218492517346625635322278115193965 : Int) * 545367417165363608284011398675207246063846779540479 = (77945240459980995218492517346625635322278115193965 : Int) * 545367417165363608284011398675207246063846779540479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH4)) = q11EdgeS001G004082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 3 2 q11EdgeS001G004082F01LogH4 q11EdgeS001G004082F01LogH3 q11EdgeS001G004082F01LogH4_exact hBridge32
theorem q11EdgeS001G004082F01LogH2_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 2 4 = q11EdgeS001G004082F01LogH2 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH2 = N3.frac (2514961253751176478824824947977713894220360484603529109520102796351987404064) (12569530336267366937924531627285844569937191084063035956835528466286007608195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F01LogH3 = N3.frac (77945240459980995218492517346625635322278115193965) (545367417165363608284011398675207246063846779540479) := rfl
  have hInt19 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545367417165363608284011398675207246063846779540479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2513906067253473387584906325457168913987438216812607191367105693257201521639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2707507197299237167129 : Int) * (77945240459980995218492517346625635322278115193965 : Int) * (2513906067253473387584906325457168913987438216812607191367105693257201521639 : Int) = (211037299540618247983724504108996046584453558184383630599420618957176485 : Int) * 4609564099593465877078041 * 545367417165363608284011398675207246063846779540479 := rfl
  have hBridge23 : ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH3) = N3.frac (211037299540618247983724504108996046584453558184383630599420618957176485) (2513906067253473387584906325457168913987438216812607191367105693257201521639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2513906067253473387584906325457168913987438216812607191367105693257201521639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12569530336267366937924531627285844569937191084063035956835528466286007608195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2513906067253473387584906325457168913987438216812607191367105693257201521639 + (211037299540618247983724504108996046584453558184383630599420618957176485 : Int) * 5) * (12569530336267366937924531627285844569937191084063035956835528466286007608195 : Int) = (2514961253751176478824824947977713894220360484603529109520102796351987404064 : Int) * 5 * 2513906067253473387584906325457168913987438216812607191367105693257201521639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH3)) = N3.frac (2514961253751176478824824947977713894220360484603529109520102796351987404064) (12569530336267366937924531627285844569937191084063035956835528466286007608195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12569530336267366937924531627285844569937191084063035956835528466286007608195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12569530336267366937924531627285844569937191084063035956835528466286007608195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2514961253751176478824824947977713894220360484603529109520102796351987404064 : Int) * 12569530336267366937924531627285844569937191084063035956835528466286007608195 = (2514961253751176478824824947977713894220360484603529109520102796351987404064 : Int) * 12569530336267366937924531627285844569937191084063035956835528466286007608195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH3)) = q11EdgeS001G004082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 2 3 q11EdgeS001G004082F01LogH3 q11EdgeS001G004082F01LogH2 q11EdgeS001G004082F01LogH3_exact hBridge32
theorem q11EdgeS001G004082F01LogH1_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 1 5 = q11EdgeS001G004082F01LogH1 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH1 = N3.frac (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921) (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F01LogH2 = N3.frac (2514961253751176478824824947977713894220360484603529109520102796351987404064) (12569530336267366937924531627285844569937191084063035956835528466286007608195) := rfl
  have hInt19 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12569530336267366937924531627285844569937191084063035956835528466286007608195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2707507197299237167129 : Int) * (2514961253751176478824824947977713894220360484603529109520102796351987404064 : Int) * (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) = (6809275695460023444647031823089288836680698619130626193110613208751514787213866954949202021812256 : Int) * 4609564099593465877078041 * 12569530336267366937924531627285844569937191084063035956835528466286007608195 := rfl
  have hBridge23 : ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH2) = N3.frac (6809275695460023444647031823089288836680698619130626193110613208751514787213866954949202021812256) (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 + (6809275695460023444647031823089288836680698619130626193110613208751514787213866954949202021812256 : Int) * 3) * (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) = (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921 : Int) * 3 * 57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH2)) = N3.frac (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921) (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921 : Int) * 57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 = (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921 : Int) * 57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH2)) = q11EdgeS001G004082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 1 4 q11EdgeS001G004082F01LogH2 q11EdgeS001G004082F01LogH1 q11EdgeS001G004082F01LogH2_exact hBridge32
theorem q11EdgeS001G004082F01LogH0_exact : hsum (q11EdgeS001G004082F01LogY ^ 2) 0 6 = q11EdgeS001G004082F01LogH0 := by
  have hBridge1 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt2 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge6 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge8 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F01LogH0 = N3.frac (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604) (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F01LogH1 = N3.frac (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921) (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995) := rfl
  have hInt19 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2707507197299237167129 : Int) * (19320161204631806572707460066421658037396870683988577005285672064102687172082821235744463995943860921 : Int) * (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) = (52309475514522116338066981777733200090845833649299198432565954516197425833288798178573121483075678733065324725518808865809 : Int) * 4609564099593465877078041 * 57940055786809039647788439103795706245680569956108339137277684352681806971886822106368544381766145995 := rfl
  have hBridge23 : ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH1) = N3.frac (52309475514522116338066981777733200090845833649299198432565954516197425833288798178573121483075678733065324725518808865809) (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 + (52309475514522116338066981777733200090845833649299198432565954516197425833288798178573121483075678733065324725518808865809 : Int) * 1) * (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) = (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604 : Int) * 1 * 267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH1)) = N3.frac (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604) (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604 : Int) * 267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 = (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604 : Int) * 267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F01LogY ^ 2) * q11EdgeS001G004082F01LogH1)) = q11EdgeS001G004082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 0 5 q11EdgeS001G004082F01LogH1 q11EdgeS001G004082F01LogH0 q11EdgeS001G004082F01LogH1_exact hBridge32
theorem q11EdgeS001G004082F01LogP0_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F01LogP0 := by
  have hBridge1 : q11EdgeS001G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082F01LogP1_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F01LogP1 := by
  have hBridge1 : q11EdgeS001G004082F01LogP1 = N3.frac (2707507197299237167129) (4609564099593465877078041) := rfl
  have hBridge2 : q11EdgeS001G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt4 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge8 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge10 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2707507197299237167129 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 1 * 4609564099593465877078041 := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogP0 * (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2707507197299237167129 : Int) * 4609564099593465877078041 = (2707507197299237167129 : Int) * 4609564099593465877078041 := rfl
  have hBridge19 : (q11EdgeS001G004082F01LogP0 * (q11EdgeS001G004082F01LogY ^ 2)) = q11EdgeS001G004082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 0 q11EdgeS001G004082F01LogP0 q11EdgeS001G004082F01LogP1 q11EdgeS001G004082F01LogP0_exact hBridge19
theorem q11EdgeS001G004082F01LogP2_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F01LogP2 := by
  have hBridge1 : q11EdgeS001G004082F01LogP2 = N3.frac (7330595223427170376312861537017389078102641) (21248081188260919803273171376956126470020004397681) := rfl
  have hBridge2 : q11EdgeS001G004082F01LogP1 = N3.frac (2707507197299237167129) (4609564099593465877078041) := rfl
  have hBridge3 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt4 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge8 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge10 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge9.trans hBridge8
  have hInt11 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21248081188260919803273171376956126470020004397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2707507197299237167129 : Int) * (2707507197299237167129 : Int) * (21248081188260919803273171376956126470020004397681 : Int) = (7330595223427170376312861537017389078102641 : Int) * 4609564099593465877078041 * 4609564099593465877078041 := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogP1 * (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (7330595223427170376312861537017389078102641) (21248081188260919803273171376956126470020004397681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21248081188260919803273171376956126470020004397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21248081188260919803273171376956126470020004397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7330595223427170376312861537017389078102641 : Int) * 21248081188260919803273171376956126470020004397681 = (7330595223427170376312861537017389078102641 : Int) * 21248081188260919803273171376956126470020004397681 := rfl
  have hBridge19 : (q11EdgeS001G004082F01LogP1 * (q11EdgeS001G004082F01LogY ^ 2)) = q11EdgeS001G004082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 1 q11EdgeS001G004082F01LogP1 q11EdgeS001G004082F01LogP2 q11EdgeS001G004082F01LogP1_exact hBridge19
theorem q11EdgeS001G004082F01LogP3_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F01LogP3 := by
  have hBridge1 : q11EdgeS001G004082F01LogP3 = N3.frac (19847639327916473347239996213195352413656803887950696219133287689) (97944392230654807308502843848980607038471618836854825637679442594436422921) := rfl
  have hBridge2 : q11EdgeS001G004082F01LogP2 = N3.frac (7330595223427170376312861537017389078102641) (21248081188260919803273171376956126470020004397681) := rfl
  have hBridge3 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt4 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge8 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge10 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge9.trans hBridge8
  have hInt11 : (21248081188260919803273171376956126470020004397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97944392230654807308502843848980607038471618836854825637679442594436422921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7330595223427170376312861537017389078102641 : Int) * (2707507197299237167129 : Int) * (97944392230654807308502843848980607038471618836854825637679442594436422921 : Int) = (19847639327916473347239996213195352413656803887950696219133287689 : Int) * 21248081188260919803273171376956126470020004397681 * 4609564099593465877078041 := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogP2 * (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (19847639327916473347239996213195352413656803887950696219133287689) (97944392230654807308502843848980607038471618836854825637679442594436422921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97944392230654807308502843848980607038471618836854825637679442594436422921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97944392230654807308502843848980607038471618836854825637679442594436422921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19847639327916473347239996213195352413656803887950696219133287689 : Int) * 97944392230654807308502843848980607038471618836854825637679442594436422921 = (19847639327916473347239996213195352413656803887950696219133287689 : Int) * 97944392230654807308502843848980607038471618836854825637679442594436422921 := rfl
  have hBridge19 : (q11EdgeS001G004082F01LogP2 * (q11EdgeS001G004082F01LogY ^ 2)) = q11EdgeS001G004082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 2 q11EdgeS001G004082F01LogP2 q11EdgeS001G004082F01LogP3 q11EdgeS001G004082F01LogP2_exact hBridge19
theorem q11EdgeS001G004082F01LogP4_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F01LogP4 := by
  have hBridge1 : q11EdgeS001G004082F01LogP4 = N3.frac (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881) (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761) := rfl
  have hBridge2 : q11EdgeS001G004082F01LogP3 = N3.frac (19847639327916473347239996213195352413656803887950696219133287689) (97944392230654807308502843848980607038471618836854825637679442594436422921) := rfl
  have hBridge3 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt4 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge8 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge10 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge9.trans hBridge8
  have hInt11 : (97944392230654807308502843848980607038471618836854825637679442594436422921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19847639327916473347239996213195352413656803887950696219133287689 : Int) * (2707507197299237167129 : Int) * (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 : Int) = (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881 : Int) * 97944392230654807308502843848980607038471618836854825637679442594436422921 * 4609564099593465877078041 := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogP3 * (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881) (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881 : Int) * 451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 = (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881 : Int) * 451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 := rfl
  have hBridge19 : (q11EdgeS001G004082F01LogP3 * (q11EdgeS001G004082F01LogY ^ 2)) = q11EdgeS001G004082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 3 q11EdgeS001G004082F01LogP3 q11EdgeS001G004082F01LogP4 q11EdgeS001G004082F01LogP3_exact hBridge19
theorem q11EdgeS001G004082F01LogP5_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F01LogP5 := by
  have hBridge1 : q11EdgeS001G004082F01LogP5 = N3.frac (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649) (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201) := rfl
  have hBridge2 : q11EdgeS001G004082F01LogP4 = N3.frac (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881) (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761) := rfl
  have hBridge3 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt4 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge8 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge10 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge9.trans hBridge8
  have hInt11 : (451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53737626329733245969194824803839491824648382399975566161530744994075693748720531174881 : Int) * (2707507197299237167129 : Int) * (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 : Int) = (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649 : Int) * 451480954182927581671078746263343165550757687969675369900865072878040054326390821608066579598177761 * 4609564099593465877078041 := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogP4 * (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649) (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649 : Int) * 2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 = (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649 : Int) * 2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 := rfl
  have hBridge19 : (q11EdgeS001G004082F01LogP4 * (q11EdgeS001G004082F01LogY ^ 2)) = q11EdgeS001G004082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 4 q11EdgeS001G004082F01LogP4 q11EdgeS001G004082F01LogP5 q11EdgeS001G004082F01LogP4_exact hBridge19
theorem q11EdgeS001G004082F01LogP6_exact : (q11EdgeS001G004082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F01LogP6 := by
  have hBridge1 : q11EdgeS001G004082F01LogP6 = N3.frac (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721) (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241) := rfl
  have hBridge2 : q11EdgeS001G004082F01LogP5 = N3.frac (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649) (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201) := rfl
  have hBridge3 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hInt4 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge8 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge10 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge9.trans hBridge8
  have hInt11 : (2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145495010053529753622912366637621154723446549998364715172375147225226035737692856182815679235648520523686649 : Int) * (2707507197299237167129 : Int) * (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 : Int) = (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721 : Int) * 2081130398051825399646096976206742780728214281845933949067735252511989768983609125562071451187553701970540335472182787646201 * 4609564099593465877078041 := rfl
  have hBridge15 : (q11EdgeS001G004082F01LogP5 * (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721) (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721 : Int) * 9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 = (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721 : Int) * 9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 := rfl
  have hBridge19 : (q11EdgeS001G004082F01LogP5 * (q11EdgeS001G004082F01LogY ^ 2)) = q11EdgeS001G004082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01LogY ^ 2) 5 q11EdgeS001G004082F01LogP5 q11EdgeS001G004082F01LogP6 q11EdgeS001G004082F01LogP5_exact hBridge19
def q11EdgeS001G004082F01LogPositive : QI := ⟨((1497594158681 : Rat) / 549755813888), ((748797079341 : Rat) / 274877906944)⟩
theorem q11EdgeS001G004082F01LogPositive_exact : logPos q11EdgeS001G004082F01LogArgument q11EdgeS001G004082F01LogK = q11EdgeS001G004082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082F01LogArgument q11EdgeS001G004082F01LogK q11EdgeS001G004082F01LogDown q11EdgeS001G004082F01LogUp q11EdgeS001G004082F01LogY q11EdgeS001G004082F01LogH0 q11EdgeS001G004082F01LogP6 q11EdgeS001G004082F01LogPositive
    q11EdgeS001G004082F01LogDown_exact q11EdgeS001G004082F01LogUp_exact q11EdgeS001G004082F01LogY_exact q11EdgeS001G004082F01LogH0_exact q11EdgeS001G004082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01LogDown = N3.frac (1047477915653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082F01LogUp = N3.frac (523738957827) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082F01LogY = N3.frac (-52033712123) (2146989543429) := rfl
  have hBridge7 : q11EdgeS001G004082F01LogH0 = N3.frac (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604) (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795) := rfl
  have hBridge8 : q11EdgeS001G004082F01LogP6 = N3.frac (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721) (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1047477915653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047477915652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2146989543429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146989543428 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52033712123 : Int) * 1 < (0 : Int) * 2146989543429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52033712122 rfl
  have hBridge16 : q11EdgeS001G004082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082F01LogY) = N3.frac (52033712123) (2146989543429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52033712123) (2146989543429))
  have hInt18 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52033712123 : Int) * (267130710558832115070920512261643056726878345337210822662125256693554884445396459911977742690552467431619075043655643223461604 : Int) * (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) = (-13899802492430706730687487663638026468708146457719007306161030102159913686732289907663159782743574562164200138617111397033996862079825292 : Int) * 2146989543429 * 267078401083317592954582445279865323526787499503561523463692690739038687019563171113799169569069391752886009718930124414595795 := rfl
  have hBridge22 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0) = N3.frac (-13899802492430706730687487663638026468708146457719007306161030102159913686732289907663159782743574562164200138617111397033996862079825292) (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13899802492430706730687487663638026468708146457719007306161030102159913686732289907663159782743574562164200138617111397033996862079825292 : Int) * (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) = (-27799604984861413461374975327276052937416292915438014612322060204319827373464579815326319565487149124328400277234222794067993724159650584 : Int) * 1 * 573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) = N3.frac (-27799604984861413461374975327276052937416292915438014612322060204319827373464579815326319565487149124328400277234222794067993724159650584) (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20596293911398496815751076532994593939163750140906015485870188655441337919167773351152067276266455934175503329372527741644481542497479307765407807333402795754389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52033712123 : Int) * (393928786891056677827495674892895588472444844020358747616819923646966575685703556151301523265408404665523222450960861390038960721 : Int) * (20596293911398496815751076532994593939163750140906015485870188655441337919167773351152067276266455934175503329372527741644481542497479307765407807333402795754389 : Int) = (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * 2146989543429 * 9593103969432353780618575076641267661397569421774523381518359879953062971517187932745880939355126151721622153370661217910024948833241059113974172241 := rfl
  have hBridge32 : ((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) = N3.frac (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683) (20596293911398496815751076532994593939163750140906015485870188655441337919167773351152067276266455934175503329372527741644481542497479307765407807333402795754389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2146989543429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52033712123 : Int) * (-52033712123 : Int) * (4609564099593465877078041 : Int) = (2707507197299237167129 : Int) * 2146989543429 * 2146989543429 := rfl
  have hBridge37 : (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) = N3.frac (2707507197299237167129) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082F01LogY ^ 2) = (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogY) := pow_two q11EdgeS001G004082F01LogY
  have hBridge39 : (q11EdgeS001G004082F01LogY ^ 2) = N3.frac (2707507197299237167129) (4609564099593465877078041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4609564099593465877078041 - (2707507197299237167129 : Int) * 1) * (4609564099593465877078041 : Int) = (4606856592396166639910912 : Int) * 1 * 4609564099593465877078041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2)) = N3.frac (4606856592396166639910912) (4609564099593465877078041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20596293911398496815751076532994593939163750140906015485870188655441337919167773351152067276266455934175503329372527741644481542497479307765407807333402795754389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4609564099593465877078041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20584196321952301682024221608429839730813435665293942703645229101675606768078856374717101476408838286876954106477018889092348713816953426769004669847085512654848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4606856592396166639910912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * 4609564099593465877078041 * (20584196321952301682024221608429839730813435665293942703645229101675606768078856374717101476408838286876954106477018889092348713816953426769004669847085512654848 : Int) = (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * 20596293911398496815751076532994593939163750140906015485870188655441337919167773351152067276266455934175503329372527741644481542497479307765407807333402795754389 * (4606856592396166639910912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))) = N3.frac (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683) (20584196321952301682024221608429839730813435665293942703645229101675606768078856374717101476408838286876954106477018889092348713816953426769004669847085512654848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20584196321952301682024221608429839730813435665293942703645229101675606768078856374717101476408838286876954106477018889092348713816953426769004669847085512654848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * (10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 : Int) = (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * 1 * 20584196321952301682024221608429839730813435665293942703645229101675606768078856374717101476408838286876954106477018889092348713816953426769004669847085512654848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2)))) = N3.frac (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683) (10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G004082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G004082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523738957827 : Int) * 1099511627776 - (1047477915653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G004082F01LogUp - q11EdgeS001G004082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047477915653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1047477915653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1047477915653 : Int) = (1 : Int) * 1099511627776 * (1047477915653 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082F01LogUp - q11EdgeS001G004082F01LogDown) / q11EdgeS001G004082F01LogDown) = N3.frac (1) (1047477915653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27799604984861413461374975327276052937416292915438014612322060204319827373464579815326319565487149124328400277234222794067993724159650584 : Int) * 10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 - (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * 573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055) * (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) = (-192103190235777208370905609628287068892160916158156478583228491577637611666983037580398044473499928225390509474402672813271718398868970136749920115044662343621867 : Int) * 573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 * 10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) = N3.frac (-192103190235777208370905609628287068892160916158156478583228491577637611666983037580398044473499928225390509474402672813271718398868970136749920115044662343621867) (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-192103190235777208370905609628287068892160916158156478583228491577637611666983037580398044473499928225390509474402672813271718398868970136749920115044662343621867 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240) * (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 : Int) = (1029411563505889998751568700550684661357512326326478960047334989030227472708666311683469378875225232494691151130566742129484544876472683446942471715647833225269039691030410577157 : Int) * 3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogK : Rat) * L2.lo)) = N3.frac (1029411563505889998751568700550684661357512326326478960047334989030227472708666311683469378875225232494691151130566742129484544876472683446942471715647833225269039691030410577157) (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27799604984861413461374975327276052937416292915438014612322060204319827373464579815326319565487149124328400277234222794067993724159650584 : Int) * 10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 + (20497577094051859337352667001404527908471872331750985024678420219777099081432990167494189293363647852390525460184587946309392901910618520683 : Int) * 573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055) * (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) = (-192103190235777208355122475265867137202399362567074992093705149882189353197980654011169678180796525796419983718512663966931013794526837418091687580573486082695957 : Int) * 573414534401619377886162231324756427085386865610256119420725240748173167230499561540639080474695644079947471999527444435247191810633281055 * 10292098160976150841012110804214919865406717832646971351822614550837803384039428187358550738204419143438477053238509444546174356908476713384502334923542756327424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) = N3.frac (-192103190235777208355122475265867137202399362567074992093705149882189353197980654011169678180796525796419983718512663966931013794526837418091687580573486082695957) (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047477915653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-192103190235777208355122475265867137202399362567074992093705149882189353197980654011169678180796525796419983718512663966931013794526837418091687580573486082695957 : Int) * 1047477915653 + (1 : Int) * 3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240) * (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) = (-192103190231994352666460425232007145044462391390886762686006210313402073264107813831970085972577311625931668920109545270018354182924133220711833806984389567193877 : Int) * 3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 * 1047477915653 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogUp - q11EdgeS001G004082F01LogDown) / q11EdgeS001G004082F01LogDown)) = N3.frac (-192103190231994352666460425232007145044462391390886762686006210313402073264107813831970085972577311625931668920109545270018354182924133220711833806984389567193877) (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-192103190231994352666460425232007145044462391390886762686006210313402073264107813831970085972577311625931668920109545270018354182924133220711833806984389567193877 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240) * (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 : Int) = (1029411563506250759985880282692959822732830584173860617885197826509486188746863070922353177065565592755462998730657525537091491714654383339047497466542315543674202845230225931003 : Int) * 3962457791975818073789662659622744148181586365569083970451706602072554302855179852133042034208701370223813665496826136150277127409763534653033398945563961186058240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogUp - q11EdgeS001G004082F01LogDown) / q11EdgeS001G004082F01LogDown)) + ((q11EdgeS001G004082F01LogK : Rat) * L2.hi)) = N3.frac (1029411563506250759985880282692959822732830584173860617885197826509486188746863070922353177065565592755462998730657525537091491714654383339047497466542315543674202845230225931003) (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995188317362 : Int) * 377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 ≤ (1029411563505889998751568700550684661357512326326478960047334989030227472708666311683469378875225232494691151130566742129484544876472683446942471715647833225269039691030410577157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284069451760527525662756822359608277491345265946378634074565723765681207647280472335410235955125260389853264911313905280517412963954659051243809817357779533198840407500712312832 rfl
  have hInt115 : (1029411563505889998751568700550684661357512326326478960047334989030227472708666311683469378875225232494691151130566742129484544876472683446942471715647833225269039691030410577157 : Int) * 1099511627776 < ((2995188317362 : Int)+1) * 377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93819970844588181142440193366742902411836417171400522653387863010342113776744095472077445835102760299521054689442371436694990086445458312975226184378285490801159592499287687167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogK : Rat) * L2.lo))) = N3.frac (2995188317362) 1099511627776 := root129_rdn_cert (2995188317362 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995188317364 : Int)-1) * 377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 < (1029411563506250759985880282692959822732830584173860617885197826509486188746863070922353177065565592755462998730657525537091491714654383339047497466542315543674202845230225931003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302841201131818442880455714502517653415255971662636599184503645983134428736347686102535143956415232631295295183523847417962326336674976203413715742132978466296310873353594339327 rfl
  have hInt119 : (1029411563506250759985880282692959822732830584173860617885197826509486188746863070922353177065565592755462998730657525537091491714654383339047497466542315543674202845230225931003 : Int) * 1099511627776 ≤ (2995188317364 : Int) * 377889422605115706805197015726351179903181683117779156727953586776023321424024567807487681790228020689374319600756276717212403050400117364219036001736065024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75048221473297263924741301223833526487925711455142557543449940792888892687676881704952537833812788058079024417232429299250076713725141160805320259603086557703689126646405660672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogUp - q11EdgeS001G004082F01LogDown) / q11EdgeS001G004082F01LogDown)) + ((q11EdgeS001G004082F01LogK : Rat) * L2.hi))) = N3.frac (2995188317364) 1099511627776 := root129_rup_cert (2995188317364 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082F01LogPositive.lo = N3.frac (1497594158681) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G004082F01LogPositive.hi = N3.frac (748797079341) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995188317362 : Int) * 549755813888 = (1497594158681 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogK : Rat) * L2.lo))) = q11EdgeS001G004082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995188317364 : Int) * 274877906944 = (748797079341 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082F01LogY * q11EdgeS001G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F01LogY) * q11EdgeS001G004082F01LogP6) / ((1 : Rat) - (q11EdgeS001G004082F01LogY ^ 2))))) + ((q11EdgeS001G004082F01LogUp - q11EdgeS001G004082F01LogDown) / q11EdgeS001G004082F01LogDown)) + ((q11EdgeS001G004082F01LogK : Rat) * L2.hi))) = q11EdgeS001G004082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082F01LogValue : QI := ⟨((1497594158681 : Rat) / 549755813888), ((748797079341 : Rat) / 274877906944)⟩
theorem q11EdgeS001G004082F01LogValue_exact : logI q11EdgeS001G004082F01LogArgument = q11EdgeS001G004082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082F01LogArgument q11EdgeS001G004082F01LogK q11EdgeS001G004082F01LogPositive q11EdgeS001G004082F01LogValue q11EdgeS001G004082F01LogK_exact q11EdgeS001G004082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01LogArgument = N3.frac (1492028492637745811535118711909902142015321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (1492028492637745811535118711909902142015321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492028492637745811535118711909902142015320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F01LogPositive.lo = N3.frac (1497594158681) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G004082F01LogPositive.hi = N3.frac (748797079341) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G004082F01LogValue.lo = N3.frac (1497594158681) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G004082F01LogValue.hi = N3.frac (748797079341) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497594158681 : Int) * 549755813888 = (1497594158681 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G004082F01LogPositive.lo = q11EdgeS001G004082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748797079341 : Int) * 274877906944 = (748797079341 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G004082F01LogPositive.hi = q11EdgeS001G004082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082F01AtanMagnitude : Rat := ((1221241763947921517861 : Rat) / 24434537587500000000)
def q11EdgeS001G004082F01AtanReduced : Rat := ((24434537587500000000 : Rat) / 1221241763947921517861)
def q11EdgeS001G004082F01AtanRatio : Rat := ((24434537587500000000 : Rat) / 1221241763947921517861)
def q11EdgeS001G004082F01AtanDown : Rat := ((21998967763 : Rat) / 1099511627776)
def q11EdgeS001G004082F01AtanUp : Rat := ((5499741941 : Rat) / 274877906944)
def q11EdgeS001G004082F01AtanIndex : Nat := 0
theorem q11EdgeS001G004082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082F01AtanArgument = q11EdgeS001G004082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082F01AtanArgument = N3.frac (1221241763947921517861) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (1221241763947921517861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221241763947921517861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082F01AtanMagnitude = N3.frac (1221241763947921517861) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221241763947921517861 : Int) * 24434537587500000000 = (1221241763947921517861 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082F01AtanArgument = q11EdgeS001G004082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082F01AtanMagnitude = q11EdgeS001G004082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G004082F01AtanMagnitude = N3.frac (1221241763947921517861) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (1221241763947921517861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196807226360421517860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (1221241763947921517861 : Int) = (24434537587500000000 : Int) * 1 * (1221241763947921517861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082F01AtanMagnitude) = N3.frac (24434537587500000000) (1221241763947921517861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082F01AtanReduced = N3.frac (24434537587500000000) (1221241763947921517861) := rfl
  have hInt14 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 1221241763947921517861 = (24434537587500000000 : Int) * 1221241763947921517861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082F01AtanMagnitude) = q11EdgeS001G004082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082F01AtanIndex_exact : atIdx q11EdgeS001G004082F01AtanReduced = q11EdgeS001G004082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G004082F01AtanReduced = N3.frac (24434537587500000000) (1221241763947921517861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221241763947921517861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221241763947921517860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 1221241763947921517861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025765463247921517860 rfl
  have hBridge13 : q11EdgeS001G004082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082F01AtanIndex]
theorem q11EdgeS001G004082F01AtanRatio_exact : (q11EdgeS001G004082F01AtanReduced - (q11EdgeS001G004082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082F01AtanReduced * ((q11EdgeS001G004082F01AtanIndex : Rat) / 4)) = q11EdgeS001G004082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G004082F01AtanReduced = N3.frac (24434537587500000000) (1221241763947921517861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 1221241763947921517861) * (1221241763947921517861 : Int) = (24434537587500000000 : Int) * 1221241763947921517861 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082F01AtanReduced - ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (1221241763947921517861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221241763947921517861 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082F01AtanReduced * ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082F01AtanReduced * ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (1221241763947921517861 : Int) = (24434537587500000000 : Int) * 1221241763947921517861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F01AtanReduced - ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F01AtanReduced * ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (1221241763947921517861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082F01AtanRatio = N3.frac (24434537587500000000) (1221241763947921517861) := rfl
  have hInt35 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221241763947921517861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 1221241763947921517861 = (24434537587500000000 : Int) * 1221241763947921517861 := rfl
  have hBridge38 : ((q11EdgeS001G004082F01AtanReduced - ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F01AtanReduced * ((q11EdgeS001G004082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082F01AtanDown_exact : rdn q11EdgeS001G004082F01AtanRatio = q11EdgeS001G004082F01AtanDown := by
  have hBridge1 : q11EdgeS001G004082F01AtanRatio = N3.frac (24434537587500000000) (1221241763947921517861) := rfl
  have hInt2 : 0 < (1221241763947921517861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21998967763 : Int) * 1221241763947921517861 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 866399948121832285057 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((21998967763 : Int)+1) * 1221241763947921517861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354841815826089232803 rfl
  have hBridge5 : (rdn q11EdgeS001G004082F01AtanRatio) = N3.frac (21998967763) 1099511627776 := root129_rdn_cert (21998967763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21998967763 : Int) * 1099511627776 = (21998967763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082F01AtanRatio) = q11EdgeS001G004082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082F01AtanUp_exact : rup q11EdgeS001G004082F01AtanRatio = q11EdgeS001G004082F01AtanUp := by
  have hBridge1 : q11EdgeS001G004082F01AtanRatio = N3.frac (24434537587500000000) (1221241763947921517861) := rfl
  have hInt2 : 0 < (1221241763947921517861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21998967764 : Int)-1) * 1221241763947921517861 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866399948121832285056 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (21998967764 : Int) * 1221241763947921517861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354841815826089232804 rfl
  have hBridge5 : (rup q11EdgeS001G004082F01AtanRatio) = N3.frac (21998967764) 1099511627776 := root129_rup_cert (21998967764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F01AtanUp = N3.frac (5499741941) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21998967764 : Int) * 274877906944 = (5499741941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082F01AtanRatio) = q11EdgeS001G004082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082F01AtanH0 : Rat := ((8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G004082F01AtanH1 : Rat := ((2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G004082F01AtanH2 : Rat := ((1224075011161148383812100640195067228871685718072226387312972415372041866013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082F01AtanH3 : Rat := ((144643626831451495438241854612899106712152252293679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082F01AtanH4 : Rat := ((13293828424517183302750415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F01AtanP1 : Rat := ((483954582637513224169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082F01AtanP2 : Rat := ((234212038055849616250784495706353645740561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082F01AtanP3 : Rat := ((113347989126000065207686033138288174901903528955094676808818809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082F01AtanP4 : Rat := ((54855278770274748890347491311734565466053485182946845124998455654371948938120594721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082F01AtanP5 : Rat := ((26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082F01AtanP6 : Rat := ((12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082F01AtanH6_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 6 0 = q11EdgeS001G004082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082F01AtanH5_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 5 1 = q11EdgeS001G004082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-483954582637513224169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH6)) = q11EdgeS001G004082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F01AtanDown ^ 2) 5 0 q11EdgeS001G004082F01AtanH6 q11EdgeS001G004082F01AtanH5 q11EdgeS001G004082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d7d345c666cb0232 : q11EdgeS001G004082F01AtanH4 = N3.frac (13293828424517183302750415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanH4_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 4 2 = q11EdgeS001G004082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH4 = N3.frac (13293828424517183302750415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7d345c666cb0232
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-483954582637513224169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-483954582637513224169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH5) = N3.frac (-483954582637513224169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-483954582637513224169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293828424517183302750415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH5)) = N3.frac (13293828424517183302750415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293828424517183302750415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293828424517183302750415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH5)) = q11EdgeS001G004082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F01AtanDown ^ 2) 4 1 q11EdgeS001G004082F01AtanH5 q11EdgeS001G004082F01AtanH4 q11EdgeS001G004082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_550eacc52054f419 : q11EdgeS001G004082F01AtanH3 = N3.frac (144643626831451495438241854612899106712152252293679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanH3_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 3 3 = q11EdgeS001G004082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH3 = N3.frac (144643626831451495438241854612899106712152252293679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_550eacc52054f419
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F01AtanH4 = N3.frac (13293828424517183302750415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7d345c666cb0232
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-483954582637513224169 : Int) * (13293828424517183302750415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6433609186841923417563403716130319112152780135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH4) = N3.frac (-6433609186841923417563403716130319112152780135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6433609186841923417563403716130319112152780135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144643626831451495438241854612899106712152252293679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH4)) = N3.frac (144643626831451495438241854612899106712152252293679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144643626831451495438241854612899106712152252293679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144643626831451495438241854612899106712152252293679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH4)) = q11EdgeS001G004082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F01AtanDown ^ 2) 3 2 q11EdgeS001G004082F01AtanH4 q11EdgeS001G004082F01AtanH3 q11EdgeS001G004082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c17cee4280c3a4e : q11EdgeS001G004082F01AtanH2 = N3.frac (1224075011161148383812100640195067228871685718072226387312972415372041866013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanH2_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 2 4 = q11EdgeS001G004082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH2 = N3.frac (1224075011161148383812100640195067228871685718072226387312972415372041866013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c17cee4280c3a4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F01AtanH3 = N3.frac (144643626831451495438241854612899106712152252293679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_550eacc52054f419
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-483954582637513224169 : Int) * (144643626831451495438241854612899106712152252293679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-70000946054391317824905563955060519352124492515510133060136424748727751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH3) = N3.frac (-70000946054391317824905563955060519352124492515510133060136424748727751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-70000946054391317824905563955060519352124492515510133060136424748727751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224075011161148383812100640195067228871685718072226387312972415372041866013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH3)) = N3.frac (1224075011161148383812100640195067228871685718072226387312972415372041866013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224075011161148383812100640195067228871685718072226387312972415372041866013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224075011161148383812100640195067228871685718072226387312972415372041866013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH3)) = q11EdgeS001G004082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F01AtanDown ^ 2) 2 3 q11EdgeS001G004082F01AtanH3 q11EdgeS001G004082F01AtanH2 q11EdgeS001G004082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_589579017433c3bf : q11EdgeS001G004082F01AtanH1 = N3.frac (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanH1_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 1 5 = q11EdgeS001G004082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH1 = N3.frac (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_589579017433c3bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F01AtanH2 = N3.frac (1224075011161148383812100640195067228871685718072226387312972415372041866013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c17cee4280c3a4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-483954582637513224169 : Int) * (1224075011161148383812100640195067228871685718072226387312972415372041866013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-592396711143502907717809098460211925417961299492714773203714663846878896755611329228798731268197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH2) = N3.frac (-592396711143502907717809098460211925417961299492714773203714663846878896755611329228798731268197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-592396711143502907717809098460211925417961299492714773203714663846878896755611329228798731268197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH2)) = N3.frac (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH2)) = q11EdgeS001G004082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F01AtanDown ^ 2) 1 4 q11EdgeS001G004082F01AtanH2 q11EdgeS001G004082F01AtanH1 q11EdgeS001G004082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed8ade30c4a77166 : q11EdgeS001G004082F01AtanH0 = N3.frac (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanH0_exact : hsum (-q11EdgeS001G004082F01AtanDown ^ 2) 0 6 = q11EdgeS001G004082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge8 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (-483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F01AtanH0 = N3.frac (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed8ade30c4a77166
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F01AtanH1 = N3.frac (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_589579017433c3bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-483954582637513224169 : Int) * (2466472629777507642258532261527372480440705762022441234515629342370816904379884223947292411680477083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1193660732130823382545084690694268565426003279297319242646357916402395093034661485894394058322174029552092926615446219027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH1) = N3.frac (-1193660732130823382545084690694268565426003279297319242646357916402395093034661485894394058322174029552092926615446219027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1193660732130823382545084690694268565426003279297319242646357916402395093034661485894394058322174029552092926615446219027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH1)) = N3.frac (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F01AtanDown ^ 2)) * q11EdgeS001G004082F01AtanH1)) = q11EdgeS001G004082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F01AtanDown ^ 2) 0 5 q11EdgeS001G004082F01AtanH1 q11EdgeS001G004082F01AtanH0 q11EdgeS001G004082F01AtanH1_exact hBridge33
theorem q11EdgeS001G004082F01AtanP0_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f47e312986fc689 : q11EdgeS001G004082F01AtanP1 = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanP1_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP1 = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f47e312986fc689
  have hBridge2 : q11EdgeS001G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge10 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (483954582637513224169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01AtanP0 * (q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483954582637513224169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (483954582637513224169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F01AtanP0 * (q11EdgeS001G004082F01AtanDown ^ 2)) = q11EdgeS001G004082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01AtanDown ^ 2) 0 q11EdgeS001G004082F01AtanP0 q11EdgeS001G004082F01AtanP1 q11EdgeS001G004082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07c1fdf4bbfeebb1 : q11EdgeS001G004082F01AtanP2 = N3.frac (234212038055849616250784495706353645740561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanP2_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP2 = N3.frac (234212038055849616250784495706353645740561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07c1fdf4bbfeebb1
  have hBridge2 : q11EdgeS001G004082F01AtanP1 = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f47e312986fc689
  have hBridge3 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge10 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483954582637513224169 : Int) * (483954582637513224169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (234212038055849616250784495706353645740561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01AtanP1 * (q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (234212038055849616250784495706353645740561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234212038055849616250784495706353645740561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (234212038055849616250784495706353645740561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F01AtanP1 * (q11EdgeS001G004082F01AtanDown ^ 2)) = q11EdgeS001G004082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01AtanDown ^ 2) 1 q11EdgeS001G004082F01AtanP1 q11EdgeS001G004082F01AtanP2 q11EdgeS001G004082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63c0973250dbaf7d : q11EdgeS001G004082F01AtanP3 = N3.frac (113347989126000065207686033138288174901903528955094676808818809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanP3_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP3 = N3.frac (113347989126000065207686033138288174901903528955094676808818809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63c0973250dbaf7d
  have hBridge2 : q11EdgeS001G004082F01AtanP2 = N3.frac (234212038055849616250784495706353645740561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07c1fdf4bbfeebb1
  have hBridge3 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge10 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234212038055849616250784495706353645740561 : Int) * (483954582637513224169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (113347989126000065207686033138288174901903528955094676808818809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01AtanP2 * (q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (113347989126000065207686033138288174901903528955094676808818809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113347989126000065207686033138288174901903528955094676808818809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (113347989126000065207686033138288174901903528955094676808818809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F01AtanP2 * (q11EdgeS001G004082F01AtanDown ^ 2)) = q11EdgeS001G004082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01AtanDown ^ 2) 2 q11EdgeS001G004082F01AtanP2 q11EdgeS001G004082F01AtanP3 q11EdgeS001G004082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_11808f02109fc868 : q11EdgeS001G004082F01AtanP4 = N3.frac (54855278770274748890347491311734565466053485182946845124998455654371948938120594721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanP4_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP4 = N3.frac (54855278770274748890347491311734565466053485182946845124998455654371948938120594721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11808f02109fc868
  have hBridge2 : q11EdgeS001G004082F01AtanP3 = N3.frac (113347989126000065207686033138288174901903528955094676808818809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63c0973250dbaf7d
  have hBridge3 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge10 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113347989126000065207686033138288174901903528955094676808818809 : Int) * (483954582637513224169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (54855278770274748890347491311734565466053485182946845124998455654371948938120594721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01AtanP3 * (q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (54855278770274748890347491311734565466053485182946845124998455654371948938120594721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54855278770274748890347491311734565466053485182946845124998455654371948938120594721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (54855278770274748890347491311734565466053485182946845124998455654371948938120594721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F01AtanP3 * (q11EdgeS001G004082F01AtanDown ^ 2)) = q11EdgeS001G004082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01AtanDown ^ 2) 3 q11EdgeS001G004082F01AtanP3 q11EdgeS001G004082F01AtanP4 q11EdgeS001G004082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_969b1f7ea006d7aa : q11EdgeS001G004082F01AtanP5 = N3.frac (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanP5_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP5 = N3.frac (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_969b1f7ea006d7aa
  have hBridge2 : q11EdgeS001G004082F01AtanP4 = N3.frac (54855278770274748890347491311734565466053485182946845124998455654371948938120594721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11808f02109fc868
  have hBridge3 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge10 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54855278770274748890347491311734565466053485182946845124998455654371948938120594721 : Int) * (483954582637513224169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01AtanP4 * (q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F01AtanP4 * (q11EdgeS001G004082F01AtanDown ^ 2)) = q11EdgeS001G004082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01AtanDown ^ 2) 4 q11EdgeS001G004082F01AtanP4 q11EdgeS001G004082F01AtanP5 q11EdgeS001G004082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1122e3fbe4540692 : q11EdgeS001G004082F01AtanP6 = N3.frac (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanP6_exact : (q11EdgeS001G004082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G004082F01AtanP6 = N3.frac (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1122e3fbe4540692
  have hBridge2 : q11EdgeS001G004082F01AtanP5 = N3.frac (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_969b1f7ea006d7aa
  have hBridge3 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21998967763 : Int) * (21998967763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (483954582637513224169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F01AtanDown ^ 2) = (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanDown) := pow_two q11EdgeS001G004082F01AtanDown
  have hBridge10 : (q11EdgeS001G004082F01AtanDown ^ 2) = N3.frac (483954582637513224169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26547463542732755755910236635571417554000167505542195419867077409041578306237926152086457833924471011849 : Int) * (483954582637513224169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F01AtanP5 * (q11EdgeS001G004082F01AtanDown ^ 2)) = N3.frac (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F01AtanP5 * (q11EdgeS001G004082F01AtanDown ^ 2)) = q11EdgeS001G004082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F01AtanDown ^ 2) 5 q11EdgeS001G004082F01AtanP5 q11EdgeS001G004082F01AtanP6 q11EdgeS001G004082F01AtanP5_exact hBridge19
def q11EdgeS001G004082F01AtanSeries : QI := ⟨((3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Rat) / (45045 * 2 ^ 520)), ((3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082F01AtanShifted : QI := ⟨((3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Rat) / (45045 * 2 ^ 520)), ((3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082F01AtanPositive : QI := ⟨((4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G004082F01AtanValue : QI := ⟨((426278198309 : Rat) / 274877906944), ((852556396619 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f640e9b534eede65 : q11EdgeS001G004082F01AtanSeries.lo = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b969acd5fd0b91dc : q11EdgeS001G004082F01AtanSeries.hi = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanSeries_exact : atser q11EdgeS001G004082F01AtanRatio = q11EdgeS001G004082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082F01AtanRatio q11EdgeS001G004082F01AtanDown q11EdgeS001G004082F01AtanUp q11EdgeS001G004082F01AtanH0 q11EdgeS001G004082F01AtanP6 q11EdgeS001G004082F01AtanSeries
    q11EdgeS001G004082F01AtanDown_exact q11EdgeS001G004082F01AtanUp_exact q11EdgeS001G004082F01AtanH0_exact q11EdgeS001G004082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01AtanDown = N3.frac (21998967763) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082F01AtanUp = N3.frac (5499741941) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G004082F01AtanH0 = N3.frac (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed8ade30c4a77166
  have hBridge7 : q11EdgeS001G004082F01AtanP6 = N3.frac (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1122e3fbe4540692
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21998967763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21998967763 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21998967763 : Int) * (8946302166839007439775214846299741875987004568873962152715588312496941615195320077905826755057355411895852397958954618328813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (196809412966348372278532115370147021365059257317592006607672310194199788628774997342316931334369658922330443616105289645795526121055319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanH0) = N3.frac (196809412966348372278532115370147021365059257317592006607672310194199788628774997342316931334369658922330443616105289645795526121055319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21998967763 : Int) * (12847766638907829026196174831565779448388490971587066317408357121648485246268842961666096474922304368258357303309633792178481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) = N3.frac (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) / (13 : Rat)) = N3.frac (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((196809412966348372278532115370147021365059257317592006607672310194199788628774997342316931334369658922330443616105289645795526121055319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanH0) - ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) / (13 : Rat))) = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((196809412966348372278532115370147021365059257317592006607672310194199788628774997342316931334369658922330443616105289645795526121055319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (282637604115880192275605332633527536899066335184160420864409574025936496350449392345001901121863711726989682770844247001469845061308003 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3093063751416817522007694437479204074150058081097540416657335353773490836749649448342694413762424565624114741260377319801144389542372741555472916344542702582267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanH0) + ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) / (13 : Rat))) = N3.frac (3093063751416817522007694437479204074150058081097540416657335353773490836749649448342694413762424565624114741260377319801144389542372741555472916344542702582267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5499741941 : Int) * 1099511627776 - (21998967763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082F01AtanUp - q11EdgeS001G004082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3093063751416817522007694437479204074150058081097540416657335353773490836749649448342694413762424565624114741260377319801144389542372741555472916344542702582267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanH0) + ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F01AtanUp - q11EdgeS001G004082F01AtanDown)) = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082F01AtanSeries.lo = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f640e9b534eede65
  have hBridge52 : q11EdgeS001G004082F01AtanSeries.hi = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b969acd5fd0b91dc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanH0) - ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) / (13 : Rat))) = q11EdgeS001G004082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanH0) + ((q11EdgeS001G004082F01AtanDown * q11EdgeS001G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F01AtanUp - q11EdgeS001G004082F01AtanDown)) = q11EdgeS001G004082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3e3325fc8eb8c03 : q11EdgeS001G004082F01AtanShifted.lo = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e967462e8221700 : q11EdgeS001G004082F01AtanShifted.hi = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanShifted_exact : atanS q11EdgeS001G004082F01AtanReduced = q11EdgeS001G004082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082F01AtanReduced q11EdgeS001G004082F01AtanRatio q11EdgeS001G004082F01AtanIndex q11EdgeS001G004082F01AtanSeries q11EdgeS001G004082F01AtanShifted
    q11EdgeS001G004082F01AtanIndex_exact q11EdgeS001G004082F01AtanRatio_exact q11EdgeS001G004082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01AtanSeries.lo = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f640e9b534eede65
  have hBridge5 : q11EdgeS001G004082F01AtanSeries.hi = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b969acd5fd0b91dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082F01AtanSeries.lo) = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082F01AtanSeries.hi) = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082F01AtanShifted.lo = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e3325fc8eb8c03
  have hBridge17 : q11EdgeS001G004082F01AtanShifted.hi = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e967462e8221700
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082F01AtanSeries.lo) = q11EdgeS001G004082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082F01AtanSeries.hi) = q11EdgeS001G004082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d50074cea4f3e4ac : q11EdgeS001G004082F01AtanPositive.lo = N3.frac (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e3f88bfb8da7f3f : q11EdgeS001G004082F01AtanPositive.hi = N3.frac (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F01AtanPositive_exact : atanP q11EdgeS001G004082F01AtanMagnitude = q11EdgeS001G004082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082F01AtanMagnitude q11EdgeS001G004082F01AtanReduced q11EdgeS001G004082F01AtanShifted q11EdgeS001G004082F01AtanPositive
    q11EdgeS001G004082F01AtanReduced_exact q11EdgeS001G004082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01AtanMagnitude = N3.frac (1221241763947921517861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (1221241763947921517861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196807226360421517860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082F01AtanShifted.lo = N3.frac (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e3325fc8eb8c03
  have hBridge24 : q11EdgeS001G004082F01AtanShifted.hi = N3.frac (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e967462e8221700
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3093063751557436685456678307541788121366091257339986019993678979263941561995974318317830756120743754036609737101271723913508150870698195619946457156164543560187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F01AtanShifted.hi) = N3.frac (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3093063751416817522005735758882681024417588136142390070826624824070664605033059089994694673842715951335163878085602804278876351040770790923752730318267838121477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F01AtanShifted.lo) = N3.frac (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082F01AtanPositive.lo = N3.frac (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d50074cea4f3e4ac
  have hBridge46 : q11EdgeS001G004082F01AtanPositive.hi = N3.frac (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e3f88bfb8da7f3f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F01AtanShifted.hi) = q11EdgeS001G004082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F01AtanShifted.lo) = q11EdgeS001G004082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082F01AtanValue_exact : atanI q11EdgeS001G004082F01AtanArgument = q11EdgeS001G004082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082F01AtanArgument q11EdgeS001G004082F01AtanMagnitude q11EdgeS001G004082F01AtanPositive q11EdgeS001G004082F01AtanValue
    q11EdgeS001G004082F01AtanMagnitude_exact q11EdgeS001G004082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01AtanArgument = N3.frac (1221241763947921517861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (1221241763947921517861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221241763947921517861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F01AtanPositive.lo = N3.frac (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d50074cea4f3e4ac
  have hBridge10 : q11EdgeS001G004082F01AtanPositive.hi = N3.frac (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e3f88bfb8da7f3f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705112793236 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1215956719338034691887411724860118103326817486072695720954818500882633463103387545306034204545733106223295932090166145467889777299396591889466351528054503360112748749737951232 rfl
  have hInt13 : (4573279086514749595698865455852205131575894892991539997170328396424612436078411157274997427864700833143011601598243262087430895756308407232590598886610353339038876188860843057 : Int) * 1099511627776 < ((1705112793236 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1733040879315599518807470873011865972905155333207501347890678692635173474077583761188303821630673948953937881640352722504314049122791558712277318977214335039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G004082F01AtanPositive.lo) = N3.frac (1705112793236) 1099511627776 := root129_rdn_cert (1705112793236 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705112793238 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1215956735591396909263829277881662769649856293291198744341019654893625276469648956734775492760446928754324272681175753823961014677522415100789455424112289465878453218101428223 rfl
  have hInt17 : (4573279086517431693405164371241467624394286739170246153764543950431773861428187410872651161385559528075397954262230554772119703829285483626135732986790307791363810056523905999 : Int) * 1099511627776 ≤ (1705112793238 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1733040863062237301431053319990321306582116525988998324504477538624181660711322349759562533415960126422909541049343114148242811744665735500954215081156548934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G004082F01AtanPositive.hi) = N3.frac (1705112793238) 1099511627776 := root129_rup_cert (1705112793238 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082F01AtanValue.lo = N3.frac (426278198309) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G004082F01AtanValue.hi = N3.frac (852556396619) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705112793236 : Int) * 274877906944 = (426278198309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082F01AtanPositive.lo) = q11EdgeS001G004082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705112793238 : Int) * 549755813888 = (852556396619 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082F01AtanPositive.hi) = q11EdgeS001G004082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082F01 : EV := ⟨⟨((843526434817 : Rat) / 549755813888), ((1687052869639 : Rat) / 1099511627776)⟩, ⟨((1497594158681 : Rat) / 1099511627776), ((748797079341 : Rat) / 549755813888)⟩, ⟨((426278198309 : Rat) / 274877906944), ((852556396619 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082F01AtU_exact : edge q11EdgeS001G004082F01U q11EdgeS001G004082Y = q11EdgeS001G004082F01 := by
  refine q11Edge082_exact q11EdgeS001G004082F01U q11EdgeS001G004082Y q11EdgeS001G004082F01LogArgument q11EdgeS001G004082F01AtanArgument q11EdgeS001G004082F01LogValue q11EdgeS001G004082F01AtanValue q11EdgeS001G004082F01
    q11EdgeS001G004082F01LogArgument_exact q11EdgeS001G004082F01AtanArgument_exact q11EdgeS001G004082F01LogValue_exact q11EdgeS001G004082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F01U = N3.frac (1221241763947921517861) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (1221241763947921517861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221241763947921517861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082F01LogValue.lo = N3.frac (1497594158681) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G004082F01LogValue.hi = N3.frac (748797079341) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497594158681 : Int) * (1099511627776 : Int) = (1497594158681 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) = N3.frac (1497594158681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748797079341 : Int) * (549755813888 : Int) = (748797079341 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) = N3.frac (748797079341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082F01AtanValue.lo = N3.frac (426278198309) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G004082F01AtanValue.hi = N3.frac (852556396619) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497594158681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398082530905 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) - (1 : Rat)) = N3.frac (398082530905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68799592335179247324825124864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221241763947921517861 : Int) * (398082530905 : Int) * (68799592335179247324825124864000 : Int) = (97231002447855036488883208398841 : Int) * 312864323564914445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) - (1 : Rat))) = N3.frac (97231002447855036488883208398841) (68799592335179247324825124864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (426278198309 : Int) * (537496815118587869725196288 : Int) = (65099441620706496497109375 : Int) * 62572864712982889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.lo) = N3.frac (65099441620706496497109375) (537496815118587869725196288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68799592335179247324825124864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68799592335179247324825124864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((97231002447855036488883208398841 : Int) * 537496815118587869725196288 + (65099441620706496497109375 : Int) * 68799592335179247324825124864000) * (68799592335179247324825124864000 : Int) = (105563730975305468040513208398841 : Int) * 68799592335179247324825124864000 * 537496815118587869725196288 := rfl
  have hBridge57 : ((q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.lo)) = N3.frac (105563730975305468040513208398841) (68799592335179247324825124864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748797079341 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199041265453 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) - (1 : Rat)) = N3.frac (199041265453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221241763947921517861 : Int) * (199041265453 : Int) * (171998980837948118312062812160000 : Int) = (243077506120248212104181981756033 : Int) * 312864323564914445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) - (1 : Rat))) = N3.frac (243077506120248212104181981756033) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (852556396619 : Int) * (1074993630237175739450392576 : Int) = (130198883241565708854140625 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.hi) = N3.frac (130198883241565708854140625) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((243077506120248212104181981756033 : Int) * 1074993630237175739450392576 + (130198883241565708854140625 : Int) * 171998980837948118312062812160000) * (171998980837948118312062812160000 : Int) = (263909327438898725520844481756033 : Int) * 171998980837948118312062812160000 * 1074993630237175739450392576 := rfl
  have hBridge77 : ((q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.hi)) = N3.frac (263909327438898725520844481756033) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68799592335179247324825124864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1687052869634 : Int) * 68799592335179247324825124864000 ≤ (105563730975305468040513208398841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52366854947778252004418562031616 rfl
  have hInt80 : (105563730975305468040513208398841 : Int) * 1099511627776 < ((1687052869634 : Int)+1) * 68799592335179247324825124864000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16432737387400995320406562832383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.lo))) = N3.frac (1687052869634) 1099511627776 := root129_rdn_cert (1687052869634 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171998980837948118312062812160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1687052869639 : Int)-1) * 171998980837948118312062812160000 < (263909327438898725520844481756033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141172032107645507890817540292607 rfl
  have hInt84 : (263909327438898725520844481756033 : Int) * 1099511627776 ≤ (1687052869639 : Int) * 171998980837948118312062812160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30826948730302610421245271867392 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.hi))) = N3.frac (1687052869639) 1099511627776 := root129_rup_cert (1687052869639 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082F01.g.lo = N3.frac (843526434817) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1687052869634 : Int) * 549755813888 = (843526434817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.lo))) = q11EdgeS001G004082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082F01.g.hi = N3.frac (1687052869639) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1687052869639 : Int) * 1099511627776 = (1687052869639 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F01AtanValue.hi))) = q11EdgeS001G004082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082F01.l.lo = N3.frac (1497594158681) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497594158681 : Int) * 1099511627776 = (1497594158681 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.lo) = q11EdgeS001G004082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082F01.l.hi = N3.frac (748797079341) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748797079341 : Int) * 549755813888 = (748797079341 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F01LogValue.hi) = q11EdgeS001G004082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082F01.a.lo = N3.frac (426278198309) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426278198309 : Int) * 274877906944 = (426278198309 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G004082F01AtanValue.lo = q11EdgeS001G004082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082F01.a.hi = N3.frac (852556396619) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852556396619 : Int) * 549755813888 = (852556396619 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082F01AtanValue.hi = q11EdgeS001G004082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082F01_exact : edge (q11EdgeS001G004082X + frequencyEdge 1) q11EdgeS001G004082Y = q11EdgeS001G004082F01 := by
  rw [q11EdgeS001G004082F01U_exact]
  exact q11EdgeS001G004082F01AtU_exact

end Li2Lean.P0.Q11Data
end
