/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082E0U : Rat := ((12031084632916449529081 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082E0LogArgument : Rat := ((144906793600285390531822492105736786664704561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082E0AtanArgument : Rat := ((12031084632916449529081 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082E0U_exact : q11EdgeS001G005082X = q11EdgeS001G005082E0U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082E0U = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031084632916449529081 : Int) * 5006094321461720845000 = (12031084632916449529081 : Int) * 5006094321461720845000 := rfl
  have hBridge6 : q11EdgeS001G005082X = q11EdgeS001G005082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G005082E0LogArgument_exact : q11EdgeS001G005082E0U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082E0LogArgument := by
  have hBridge1 : q11EdgeS001G005082E0U = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031084632916449529081 : Int) * (12031084632916449529081 : Int) * (25060980355371287241296828628707514025000000 : Int) = (144746997444398339115499992105736786664704561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082E0U * q11EdgeS001G005082E0U) = N3.frac (144746997444398339115499992105736786664704561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0U ^ 2) = (q11EdgeS001G005082E0U * q11EdgeS001G005082E0U) := pow_two q11EdgeS001G005082E0U
  have hBridge8 : (q11EdgeS001G005082E0U ^ 2) = N3.frac (144746997444398339115499992105736786664704561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144746997444398339115499992105736786664704561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (144906793600285390531822492105736786664704561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082E0U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (144906793600285390531822492105736786664704561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082E0LogArgument = N3.frac (144906793600285390531822492105736786664704561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144906793600285390531822492105736786664704561 : Int) * 25060980355371287241296828628707514025000000 = (144906793600285390531822492105736786664704561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082E0U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082E0AtanArgument_exact : q11EdgeS001G005082E0U / q11EdgeS001G005082Y = q11EdgeS001G005082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G005082E0U = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031084632916449529081 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (12031084632916449529081 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082E0U / q11EdgeS001G005082Y) = N3.frac (12031084632916449529081) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082E0AtanArgument = N3.frac (12031084632916449529081) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031084632916449529081 : Int) * 399745113650000000000 = (12031084632916449529081 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082E0U / q11EdgeS001G005082Y) = q11EdgeS001G005082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082E0LogK : Int := 3
def q11EdgeS001G005082E0LogDown : Rat := ((794695090973 : Rat) / 1099511627776)
def q11EdgeS001G005082E0LogUp : Rat := ((397347545487 : Rat) / 549755813888)
def q11EdgeS001G005082E0LogY : Rat := ((-304816536803 : Rat) / 1894206718749)
theorem q11EdgeS001G005082E0LogK_exact : logRed q11EdgeS001G005082E0LogArgument = q11EdgeS001G005082E0LogK := by
  have hBridge1 : q11EdgeS001G005082E0LogArgument = N3.frac (144906793600285390531822492105736786664704561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10220834900543617232512375702723977414366959 : Int) * 144906793600285390531822492105736786664704561 + (59098582431881278651651680166632679953195863 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082E0LogArgument.num = (144906793600285390531822492105736786664704561 : Int) ∧ q11EdgeS001G005082E0LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (-10220834900543617232512375702723977414366959) (59098582431881278651651680166632679953195863) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144906793600285390531822492105736786664704561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144906793600285390531822492105736786664704561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144906793600285390531822492105736786664704561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144906793600285390531822492105736786664704561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (144906793600285390531822492105736786664704561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082E0LogArgument / pow2z (2 : Int)) = N3.frac (144906793600285390531822492105736786664704561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (100243921421485148965187314514830056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100243921421485148965187314514830056099999999 rfl
  have hInt41 : (4 : Int) * 100243921421485148965187314514830056100000000 < (144906793600285390531822492105736786664704561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33744695114915575734718218257890135594113682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G005082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144906793600285390531822492105736786664704561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G005082E0LogDown_exact : rdn (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK) = q11EdgeS001G005082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogArgument = N3.frac (144906793600285390531822492105736786664704561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200487842842970297930374629029660112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144906793600285390531822492105736786664704561 : Int) * 1 * (200487842842970297930374629029660112200000000 : Int) = (144906793600285390531822492105736786664704561 : Int) * 25060980355371287241296828628707514025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK) = N3.frac (144906793600285390531822492105736786664704561) (200487842842970297930374629029660112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200487842842970297930374629029660112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794695090973 : Int) * 200487842842970297930374629029660112200000000 ≤ (144906793600285390531822492105736786664704561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175841374480027186370694633464574620641486336 rfl
  have hInt18 : (144906793600285390531822492105736786664704561 : Int) * 1099511627776 < ((794695090973 : Int)+1) * 200487842842970297930374629029660112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24646468362943111559679995565085491558513663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK)) = N3.frac (794695090973) 1099511627776 := root129_rdn_cert (794695090973 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082E0LogDown = N3.frac (794695090973) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794695090973 : Int) * 1099511627776 = (794695090973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK)) = q11EdgeS001G005082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082E0LogUp_exact : rup (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK) = q11EdgeS001G005082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogArgument = N3.frac (144906793600285390531822492105736786664704561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200487842842970297930374629029660112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144906793600285390531822492105736786664704561 : Int) * 1 * (200487842842970297930374629029660112200000000 : Int) = (144906793600285390531822492105736786664704561 : Int) * 25060980355371287241296828628707514025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK) = N3.frac (144906793600285390531822492105736786664704561) (200487842842970297930374629029660112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200487842842970297930374629029660112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794695090974 : Int)-1) * 200487842842970297930374629029660112200000000 < (144906793600285390531822492105736786664704561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175841374480027186370694633464574620641486335 rfl
  have hInt18 : (144906793600285390531822492105736786664704561 : Int) * 1099511627776 ≤ (794695090974 : Int) * 200487842842970297930374629029660112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24646468362943111559679995565085491558513664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK)) = N3.frac (794695090974) 1099511627776 := root129_rup_cert (794695090974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082E0LogUp = N3.frac (397347545487) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794695090974 : Int) * 549755813888 = (397347545487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082E0LogArgument / pow2z q11EdgeS001G005082E0LogK)) = q11EdgeS001G005082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082E0LogY_exact : logCoordinate q11EdgeS001G005082E0LogDown = q11EdgeS001G005082E0LogY := by
  have hBridge1 : q11EdgeS001G005082E0LogDown = N3.frac (794695090973) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794695090973 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304816536803 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082E0LogDown - (1 : Rat)) = N3.frac (-304816536803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794695090973 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894206718749 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082E0LogDown + (1 : Rat)) = N3.frac (1894206718749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304816536803 : Int) * 1099511627776 * (1894206718749 : Int) = (-304816536803 : Int) * 1099511627776 * (1894206718749 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082E0LogDown - (1 : Rat)) / (q11EdgeS001G005082E0LogDown + (1 : Rat))) = N3.frac (-304816536803) (1894206718749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082E0LogDown = ((q11EdgeS001G005082E0LogDown - (1 : Rat)) / (q11EdgeS001G005082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082E0LogDown = N3.frac (-304816536803) (1894206718749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt23 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304816536803 : Int) * 1894206718749 = (-304816536803 : Int) * 1894206718749 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082E0LogDown = q11EdgeS001G005082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082E0LogH0 : Rat := ((76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684 : Rat) / 76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795)
def q11EdgeS001G005082E0LogH1 : Rat := ((7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121 : Rat) / 21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795)
def q11EdgeS001G005082E0LogH2 : Rat := ((1207968257181090005498310772917147968208049793089662697883589601348142481184 : Rat) / 5927938796879190316100132719618302313739236681413036106152511175534719791795)
def q11EdgeS001G005082E0LogH3 : Rat := ((48175107106990765018839122643476774939400868286285 : Rat) / 330429612699643037076600232231549942617198032083359)
def q11EdgeS001G005082E0LogH4 : Rat := ((1492756596921094701871196 : Rat) / 13156070008964128356458337)
def q11EdgeS001G005082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082E0LogP1 : Rat := ((92913121108574653460809 : Rat) / 3588019093353853188125001)
def q11EdgeS001G005082E0LogP2 : Rat := ((8632848074136660840862886123912763760898934481 : Rat) / 12873881014271806639348060996034413348722001250001)
def q11EdgeS001G005082E0LogP3 : Rat := ((802104858624185027272255396410544239660346787688918736240387192255129 : Rat) / 46191730884772911554027008204817940107058987127893787840149437731439375001)
def q11EdgeS001G005082E0LogP4 : Rat := ((74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361 : Rat) / 165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001)
def q11EdgeS001G005082E0LogP5 : Rat := ((6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049 : Rat) / 594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001)
def q11EdgeS001G005082E0LogP6 : Rat := ((643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641 : Rat) / 2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001)
theorem q11EdgeS001G005082E0LogH6_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 6 0 = q11EdgeS001G005082E0LogH6 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082E0LogH5_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 5 1 = q11EdgeS001G005082E0LogH5 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92913121108574653460809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588019093353853188125001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH6)) = q11EdgeS001G005082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 5 0 q11EdgeS001G005082E0LogH6 q11EdgeS001G005082E0LogH5 q11EdgeS001G005082E0LogH6_exact hBridge32
theorem q11EdgeS001G005082E0LogH4_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 4 2 = q11EdgeS001G005082E0LogH4 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH4 = N3.frac (1492756596921094701871196) (13156070008964128356458337) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39468210026892385069375011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92913121108574653460809 : Int) * (1 : Int) * (39468210026892385069375011 : Int) = (92913121108574653460809 : Int) * 3588019093353853188125001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH5) = N3.frac (92913121108574653460809) (39468210026892385069375011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39468210026892385069375011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13156070008964128356458337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39468210026892385069375011 + (92913121108574653460809 : Int) * 9) * (13156070008964128356458337 : Int) = (1492756596921094701871196 : Int) * 9 * 39468210026892385069375011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH5)) = N3.frac (1492756596921094701871196) (13156070008964128356458337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13156070008964128356458337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13156070008964128356458337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1492756596921094701871196 : Int) * 13156070008964128356458337 = (1492756596921094701871196 : Int) * 13156070008964128356458337 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH5)) = q11EdgeS001G005082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 4 1 q11EdgeS001G005082E0LogH5 q11EdgeS001G005082E0LogH4 q11EdgeS001G005082E0LogH5_exact hBridge32
theorem q11EdgeS001G005082E0LogH3_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 3 3 = q11EdgeS001G005082E0LogH3 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH3 = N3.frac (48175107106990765018839122643476774939400868286285) (330429612699643037076600232231549942617198032083359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E0LogH4 = N3.frac (1492756596921094701871196) (13156070008964128356458337) := rfl
  have hInt19 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13156070008964128356458337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47204230385663291010942890318792848945314004583337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92913121108574653460809 : Int) * (1492756596921094701871196 : Int) * (47204230385663291010942890318792848945314004583337 : Int) = (138696674475353429699461760669132284869551957564 : Int) * 3588019093353853188125001 * 13156070008964128356458337 := rfl
  have hBridge23 : ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH4) = N3.frac (138696674475353429699461760669132284869551957564) (47204230385663291010942890318792848945314004583337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47204230385663291010942890318792848945314004583337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (330429612699643037076600232231549942617198032083359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47204230385663291010942890318792848945314004583337 + (138696674475353429699461760669132284869551957564 : Int) * 7) * (330429612699643037076600232231549942617198032083359 : Int) = (48175107106990765018839122643476774939400868286285 : Int) * 7 * 47204230385663291010942890318792848945314004583337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH4)) = N3.frac (48175107106990765018839122643476774939400868286285) (330429612699643037076600232231549942617198032083359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330429612699643037076600232231549942617198032083359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330429612699643037076600232231549942617198032083359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48175107106990765018839122643476774939400868286285 : Int) * 330429612699643037076600232231549942617198032083359 = (48175107106990765018839122643476774939400868286285 : Int) * 330429612699643037076600232231549942617198032083359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH4)) = q11EdgeS001G005082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 3 2 q11EdgeS001G005082E0LogH4 q11EdgeS001G005082E0LogH3 q11EdgeS001G005082E0LogH4_exact hBridge32
theorem q11EdgeS001G005082E0LogH2_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 2 4 = q11EdgeS001G005082E0LogH2 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH2 = N3.frac (1207968257181090005498310772917147968208049793089662697883589601348142481184) (5927938796879190316100132719618302313739236681413036106152511175534719791795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E0LogH3 = N3.frac (48175107106990765018839122643476774939400868286285) (330429612699643037076600232231549942617198032083359) := rfl
  have hInt19 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330429612699643037076600232231549942617198032083359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1185587759375838063220026543923660462747847336282607221230502235106943958359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92913121108574653460809 : Int) * (48175107106990765018839122643476774939400868286285 : Int) * (1185587759375838063220026543923660462747847336282607221230502235106943958359 : Int) = (4476099561050388455656845798697501092040491361411095330617473248239704565 : Int) * 3588019093353853188125001 * 330429612699643037076600232231549942617198032083359 := rfl
  have hBridge23 : ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH3) = N3.frac (4476099561050388455656845798697501092040491361411095330617473248239704565) (1185587759375838063220026543923660462747847336282607221230502235106943958359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1185587759375838063220026543923660462747847336282607221230502235106943958359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5927938796879190316100132719618302313739236681413036106152511175534719791795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1185587759375838063220026543923660462747847336282607221230502235106943958359 + (4476099561050388455656845798697501092040491361411095330617473248239704565 : Int) * 5) * (5927938796879190316100132719618302313739236681413036106152511175534719791795 : Int) = (1207968257181090005498310772917147968208049793089662697883589601348142481184 : Int) * 5 * 1185587759375838063220026543923660462747847336282607221230502235106943958359 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH3)) = N3.frac (1207968257181090005498310772917147968208049793089662697883589601348142481184) (5927938796879190316100132719618302313739236681413036106152511175534719791795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5927938796879190316100132719618302313739236681413036106152511175534719791795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5927938796879190316100132719618302313739236681413036106152511175534719791795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1207968257181090005498310772917147968208049793089662697883589601348142481184 : Int) * 5927938796879190316100132719618302313739236681413036106152511175534719791795 = (1207968257181090005498310772917147968208049793089662697883589601348142481184 : Int) * 5927938796879190316100132719618302313739236681413036106152511175534719791795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH3)) = q11EdgeS001G005082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 2 3 q11EdgeS001G005082E0LogH3 q11EdgeS001G005082E0LogH2 q11EdgeS001G005082E0LogH3_exact hBridge32
theorem q11EdgeS001G005082E0LogH1_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 1 5 = q11EdgeS001G005082E0LogH1 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH1 = N3.frac (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121) (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E0LogH2 = N3.frac (1207968257181090005498310772917147968208049793089662697883589601348142481184) (5927938796879190316100132719618302313739236681413036106152511175534719791795) := rfl
  have hInt19 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5927938796879190316100132719618302313739236681413036106152511175534719791795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92913121108574653460809 : Int) * (1207968257181090005498310772917147968208049793089662697883589601348142481184 : Int) * (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) = (112236100974780469507849464271762580744330910954386870271059546958010678989311157960748017763917856 : Int) * 3588019093353853188125001 * 5927938796879190316100132719618302313739236681413036106152511175534719791795 := rfl
  have hBridge23 : ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH2) = N3.frac (112236100974780469507849464271762580744330910954386870271059546958010678989311157960748017763917856) (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 + (112236100974780469507849464271762580744330910954386870271059546958010678989311157960748017763917856 : Int) * 3) * (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) = (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121 : Int) * 3 * 21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH2)) = N3.frac (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121) (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121 : Int) * 21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 = (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121 : Int) * 21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH2)) = q11EdgeS001G005082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 1 4 q11EdgeS001G005082E0LogH2 q11EdgeS001G005082E0LogH1 q11EdgeS001G005082E0LogH2_exact hBridge32
theorem q11EdgeS001G005082E0LogH0_exact : hsum (q11EdgeS001G005082E0LogY ^ 2) 0 6 = q11EdgeS001G005082E0LogH0 := by
  have hBridge1 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt2 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge6 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge8 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082E0LogH0 = N3.frac (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684) (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082E0LogH1 = N3.frac (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121) (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795) := rfl
  have hInt19 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92913121108574653460809 : Int) * (7202088630119981706452371370799742491646109758656168295570341667974321518102378822761205518148640121 : Int) * (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) = (669168533125026382018705283613425073675483657711991665921650330185581499909576759363027566004697769480369798172009718517889 : Int) * 3588019093353853188125001 * 21269557587435603710833565719583939732705336543105344275897846363048932517339202994401372501154166795 := rfl
  have hBridge23 : ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH1) = N3.frac (669168533125026382018705283613425073675483657711991665921650330185581499909576759363027566004697769480369798172009718517889) (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 + (669168533125026382018705283613425073675483657711991665921650330185581499909576759363027566004697769480369798172009718517889 : Int) * 1) * (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) = (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684 : Int) * 1 * 76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH1)) = N3.frac (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684) (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684 : Int) * 76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 = (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684 : Int) * 76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082E0LogY ^ 2) * q11EdgeS001G005082E0LogH1)) = q11EdgeS001G005082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 0 5 q11EdgeS001G005082E0LogH1 q11EdgeS001G005082E0LogH0 q11EdgeS001G005082E0LogH1_exact hBridge32
theorem q11EdgeS001G005082E0LogP0_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082E0LogP0 := by
  have hBridge1 : q11EdgeS001G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082E0LogP1_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082E0LogP1 := by
  have hBridge1 : q11EdgeS001G005082E0LogP1 = N3.frac (92913121108574653460809) (3588019093353853188125001) := rfl
  have hBridge2 : q11EdgeS001G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt4 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge8 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge10 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92913121108574653460809 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1 * 3588019093353853188125001 := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogP0 * (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92913121108574653460809 : Int) * 3588019093353853188125001 = (92913121108574653460809 : Int) * 3588019093353853188125001 := rfl
  have hBridge19 : (q11EdgeS001G005082E0LogP0 * (q11EdgeS001G005082E0LogY ^ 2)) = q11EdgeS001G005082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 0 q11EdgeS001G005082E0LogP0 q11EdgeS001G005082E0LogP1 q11EdgeS001G005082E0LogP0_exact hBridge19
theorem q11EdgeS001G005082E0LogP2_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082E0LogP2 := by
  have hBridge1 : q11EdgeS001G005082E0LogP2 = N3.frac (8632848074136660840862886123912763760898934481) (12873881014271806639348060996034413348722001250001) := rfl
  have hBridge2 : q11EdgeS001G005082E0LogP1 = N3.frac (92913121108574653460809) (3588019093353853188125001) := rfl
  have hBridge3 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt4 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge8 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge10 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge9.trans hBridge8
  have hInt11 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12873881014271806639348060996034413348722001250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92913121108574653460809 : Int) * (92913121108574653460809 : Int) * (12873881014271806639348060996034413348722001250001 : Int) = (8632848074136660840862886123912763760898934481 : Int) * 3588019093353853188125001 * 3588019093353853188125001 := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogP1 * (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (8632848074136660840862886123912763760898934481) (12873881014271806639348060996034413348722001250001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12873881014271806639348060996034413348722001250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12873881014271806639348060996034413348722001250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8632848074136660840862886123912763760898934481 : Int) * 12873881014271806639348060996034413348722001250001 = (8632848074136660840862886123912763760898934481 : Int) * 12873881014271806639348060996034413348722001250001 := rfl
  have hBridge19 : (q11EdgeS001G005082E0LogP1 * (q11EdgeS001G005082E0LogY ^ 2)) = q11EdgeS001G005082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 1 q11EdgeS001G005082E0LogP1 q11EdgeS001G005082E0LogP2 q11EdgeS001G005082E0LogP1_exact hBridge19
theorem q11EdgeS001G005082E0LogP3_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082E0LogP3 := by
  have hBridge1 : q11EdgeS001G005082E0LogP3 = N3.frac (802104858624185027272255396410544239660346787688918736240387192255129) (46191730884772911554027008204817940107058987127893787840149437731439375001) := rfl
  have hBridge2 : q11EdgeS001G005082E0LogP2 = N3.frac (8632848074136660840862886123912763760898934481) (12873881014271806639348060996034413348722001250001) := rfl
  have hBridge3 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt4 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge8 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge10 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge9.trans hBridge8
  have hInt11 : (12873881014271806639348060996034413348722001250001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46191730884772911554027008204817940107058987127893787840149437731439375001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8632848074136660840862886123912763760898934481 : Int) * (92913121108574653460809 : Int) * (46191730884772911554027008204817940107058987127893787840149437731439375001 : Int) = (802104858624185027272255396410544239660346787688918736240387192255129 : Int) * 12873881014271806639348060996034413348722001250001 * 3588019093353853188125001 := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogP2 * (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (802104858624185027272255396410544239660346787688918736240387192255129) (46191730884772911554027008204817940107058987127893787840149437731439375001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46191730884772911554027008204817940107058987127893787840149437731439375001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46191730884772911554027008204817940107058987127893787840149437731439375001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (802104858624185027272255396410544239660346787688918736240387192255129 : Int) * 46191730884772911554027008204817940107058987127893787840149437731439375001 = (802104858624185027272255396410544239660346787688918736240387192255129 : Int) * 46191730884772911554027008204817940107058987127893787840149437731439375001 := rfl
  have hBridge19 : (q11EdgeS001G005082E0LogP2 * (q11EdgeS001G005082E0LogY ^ 2)) = q11EdgeS001G005082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 2 q11EdgeS001G005082E0LogP2 q11EdgeS001G005082E0LogP3 q11EdgeS001G005082E0LogP2_exact hBridge19
theorem q11EdgeS001G005082E0LogP4_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082E0LogP4 := by
  have hBridge1 : q11EdgeS001G005082E0LogP4 = N3.frac (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361) (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001) := rfl
  have hBridge2 : q11EdgeS001G005082E0LogP3 = N3.frac (802104858624185027272255396410544239660346787688918736240387192255129) (46191730884772911554027008204817940107058987127893787840149437731439375001) := rfl
  have hBridge3 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt4 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge8 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge10 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge9.trans hBridge8
  have hInt11 : (46191730884772911554027008204817940107058987127893787840149437731439375001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (802104858624185027272255396410544239660346787688918736240387192255129 : Int) * (92913121108574653460809 : Int) * (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 : Int) = (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361 : Int) * 46191730884772911554027008204817940107058987127893787840149437731439375001 * 3588019093353853188125001 := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogP3 * (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361) (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361 : Int) * 165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 = (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361 : Int) * 165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 := rfl
  have hBridge19 : (q11EdgeS001G005082E0LogP3 * (q11EdgeS001G005082E0LogY ^ 2)) = q11EdgeS001G005082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 3 q11EdgeS001G005082E0LogP3 q11EdgeS001G005082E0LogP4 q11EdgeS001G005082E0LogP3_exact hBridge19
theorem q11EdgeS001G005082E0LogP5_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082E0LogP5 := by
  have hBridge1 : q11EdgeS001G005082E0LogP5 = N3.frac (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049) (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001) := rfl
  have hBridge2 : q11EdgeS001G005082E0LogP4 = N3.frac (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361) (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001) := rfl
  have hBridge3 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt4 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge8 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge10 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge9.trans hBridge8
  have hInt11 : (165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74526065871125054029687450131228607040367823313319287766103946901492581560550500321130739361 : Int) * (92913121108574653460809 : Int) * (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 : Int) = (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049 : Int) * 165736812369628080863638174438316413501600025011210474877126075556225448187058724631699006502500001 * 3588019093353853188125001 := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogP4 * (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049) (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049 : Int) * 594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 = (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049 : Int) * 594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 := rfl
  have hBridge19 : (q11EdgeS001G005082E0LogP4 * (q11EdgeS001G005082E0LogY ^ 2)) = q11EdgeS001G005082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 4 q11EdgeS001G005082E0LogP4 q11EdgeS001G005082E0LogP5 q11EdgeS001G005082E0LogP4_exact hBridge19
theorem q11EdgeS001G005082E0LogP6_exact : (q11EdgeS001G005082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082E0LogP6 := by
  have hBridge1 : q11EdgeS001G005082E0LogP6 = N3.frac (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641) (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001) := rfl
  have hBridge2 : q11EdgeS001G005082E0LogP5 = N3.frac (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049) (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001) := rfl
  have hBridge3 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hInt4 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge8 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge10 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge9.trans hBridge8
  have hInt11 : (594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6924449384029454326946714995111141063422342132619672486119643957635184184108373355688623320746929777233951607203049 : Int) * (92913121108574653460809 : Int) * (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 : Int) = (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641 : Int) * 594666847253830626894349697399279883458557883502732124855935255064588793791263824149088715663072502765548455835672190625001 * 3588019093353853188125001 := rfl
  have hBridge15 : (q11EdgeS001G005082E0LogP5 * (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641) (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641 : Int) * 2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 = (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641 : Int) * 2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 := rfl
  have hBridge19 : (q11EdgeS001G005082E0LogP5 * (q11EdgeS001G005082E0LogY ^ 2)) = q11EdgeS001G005082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0LogY ^ 2) 5 q11EdgeS001G005082E0LogP5 q11EdgeS001G005082E0LogP6 q11EdgeS001G005082E0LogP5_exact hBridge19
def q11EdgeS001G005082E0LogPositive : QI := ⟨((964699772541 : Rat) / 549755813888), ((241174943163 : Rat) / 137438953472)⟩
theorem q11EdgeS001G005082E0LogPositive_exact : logPos q11EdgeS001G005082E0LogArgument q11EdgeS001G005082E0LogK = q11EdgeS001G005082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082E0LogArgument q11EdgeS001G005082E0LogK q11EdgeS001G005082E0LogDown q11EdgeS001G005082E0LogUp q11EdgeS001G005082E0LogY q11EdgeS001G005082E0LogH0 q11EdgeS001G005082E0LogP6 q11EdgeS001G005082E0LogPositive
    q11EdgeS001G005082E0LogDown_exact q11EdgeS001G005082E0LogUp_exact q11EdgeS001G005082E0LogY_exact q11EdgeS001G005082E0LogH0_exact q11EdgeS001G005082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0LogDown = N3.frac (794695090973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082E0LogUp = N3.frac (397347545487) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082E0LogY = N3.frac (-304816536803) (1894206718749) := rfl
  have hBridge7 : q11EdgeS001G005082E0LogH0 = N3.frac (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684) (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795) := rfl
  have hBridge8 : q11EdgeS001G005082E0LogP6 = N3.frac (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641) (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794695090973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794695090972 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894206718749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894206718748 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304816536803 : Int) * 1 < (0 : Int) * 1894206718749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304816536802 rfl
  have hBridge16 : q11EdgeS001G005082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082E0LogY) = N3.frac (304816536803) (1894206718749) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304816536803) (1894206718749))
  have hInt18 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304816536803 : Int) * (76984747264033290166793583116521010117523745373895947689100008063474476703121767525162746076099002291059088297083274182059684 : Int) * (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) = (-23466224047676856950343614236541265917810912086988555134267115409827664588028282355824180417869775370524193905755510442271535390328550252 : Int) * 1894206718749 * 76315578730908263784774877832907585043848261716183956023178357733288895203212190765799718510094304521578718498911264463541795 := rfl
  have hBridge22 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0) = N3.frac (-23466224047676856950343614236541265917810912086988555134267115409827664588028282355824180417869775370524193905755510442271535390328550252) (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23466224047676856950343614236541265917810912086988555134267115409827664588028282355824180417869775370524193905755510442271535390328550252 : Int) * (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) = (-46932448095353713900687228473082531835621824173977110268534230819655329176056564711648360835739550741048387811511020884543070780657100504 : Int) * 1 * 144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) = N3.frac (-46932448095353713900687228473082531835621824173977110268534230819655329176056564711648360835739550741048387811511020884543070780657100504) (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4041623418870583164564930014518790613747344441573854176731211645144618000214438953593325674964373047904080597133852948794713714624483836246690710804361015468749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304816536803 : Int) * (643372204228523849721484032426092807103906376248791268474252276457103059795441406564839437107114567529965616176816922594192351880626806641 : Int) * (4041623418870583164564930014518790613747344441573854176731211645144618000214438953593325674964373047904080597133852948794713714624483836246690710804361015468749 : Int) = (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * 1894206718749 * 2133676002131283666458096971199568928104111662444159139319733132629581289382209111057566764886880493580747139680386954035765322447608175853503750001 := rfl
  have hBridge32 : ((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) = N3.frac (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723) (4041623418870583164564930014518790613747344441573854176731211645144618000214438953593325674964373047904080597133852948794713714624483836246690710804361015468749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894206718749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304816536803 : Int) * (-304816536803 : Int) * (3588019093353853188125001 : Int) = (92913121108574653460809 : Int) * 1894206718749 * 1894206718749 := rfl
  have hBridge37 : (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) = N3.frac (92913121108574653460809) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082E0LogY ^ 2) = (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogY) := pow_two q11EdgeS001G005082E0LogY
  have hBridge39 : (q11EdgeS001G005082E0LogY ^ 2) = N3.frac (92913121108574653460809) (3588019093353853188125001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3588019093353853188125001 - (92913121108574653460809 : Int) * 1) * (3588019093353853188125001 : Int) = (3495105972245278534664192 : Int) * 1 * 3588019093353853188125001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2)) = N3.frac (3495105972245278534664192) (3588019093353853188125001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4041623418870583164564930014518790613747344441573854176731211645144618000214438953593325674964373047904080597133852948794713714624483836246690710804361015468749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3588019093353853188125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3936964040973638404773838581156214031373803749373441779497481298824884107852184541956540292461574216685246711190271380653852036863391216503877270494597305335808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3495105972245278534664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * 3588019093353853188125001 * (3936964040973638404773838581156214031373803749373441779497481298824884107852184541956540292461574216685246711190271380653852036863391216503877270494597305335808 : Int) = (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * 4041623418870583164564930014518790613747344441573854176731211645144618000214438953593325674964373047904080597133852948794713714624483836246690710804361015468749 * (3495105972245278534664192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))) = N3.frac (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723) (3936964040973638404773838581156214031373803749373441779497481298824884107852184541956540292461574216685246711190271380653852036863391216503877270494597305335808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3936964040973638404773838581156214031373803749373441779497481298824884107852184541956540292461574216685246711190271380653852036863391216503877270494597305335808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * (1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 : Int) = (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * 1 * 3936964040973638404773838581156214031373803749373441779497481298824884107852184541956540292461574216685246711190271380653852036863391216503877270494597305335808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2)))) = N3.frac (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723) (1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G005082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G005082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397347545487 : Int) * 1099511627776 - (794695090973 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G005082E0LogUp - q11EdgeS001G005082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794695090973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794695090973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794695090973 : Int) = (1 : Int) * 1099511627776 * (794695090973 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082E0LogUp - q11EdgeS001G005082E0LogDown) / q11EdgeS001G005082E0LogDown) = N3.frac (1) (794695090973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-46932448095353713900687228473082531835621824173977110268534230819655329176056564711648360835739550741048387811511020884543070780657100504 : Int) * 1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 - (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * 144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455) * (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) = (-35150117074392286723618727873518349667071305892055476196725699330024888484638784853582217364424113348318406601203221040960371856287328732220703612146706922112501 : Int) * 144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 * 1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) = N3.frac (-35150117074392286723618727873518349667071305892055476196725699330024888484638784853582217364424113348318406601203221040960371856287328732220703612146706922112501) (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35150117074392286723618727873518349667071305892055476196725699330024888484638784853582217364424113348318406601203221040960371856287328732220703612146706922112501 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720) * (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 : Int) = (18118263600861162800668827093400336196065754367472558131213657768257441076861148204013237952860608824989299440924301648080383582220024445764878892174596232928362682459102481947 : Int) * 108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogK : Rat) * L2.lo)) = N3.frac (18118263600861162800668827093400336196065754367472558131213657768257441076861148204013237952860608824989299440924301648080383582220024445764878892174596232928362682459102481947) (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-46932448095353713900687228473082531835621824173977110268534230819655329176056564711648360835739550741048387811511020884543070780657100504 : Int) * 1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 + (196110487168251072260991978869784963514081457780906048771146972684593085276901075155801466086746591426635193048685287641325835261082207269194741308723 : Int) * 144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455) * (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) = (-35150117052820133135111109924809231991394959905506515840826033965198721489333545473123099097285952078776281544273349805604990215741486853501660812535285378152971 : Int) * 144557481977304715972286969283519212560061483113260206848342791991963667470955889435281322327913571602372818633131052988400071245971614455 * 1968482020486819202386919290578107015686901874686720889748740649412442053926092270978270146230787108342623355595135690326926018431695608251938635247298652667904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) = N3.frac (-35150117052820133135111109924809231991394959905506515840826033965198721489333545473123099097285952078776281544273349805604990215741486853501660812535285378152971) (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794695090973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35150117052820133135111109924809231991394959905506515840826033965198721489333545473123099097285952078776281544273349805604990215741486853501660812535285378152971 : Int) * 794695090973 + (1 : Int) * 108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720) * (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) = (-35150117052683896593125910417939645769592974829633644744713604137025520478484013573524549247689654894675778128769606777228420660797365135003169993427764457208331 : Int) * 108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 * 794695090973 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogUp - q11EdgeS001G005082E0LogDown) / q11EdgeS001G005082E0LogDown)) = N3.frac (-35150117052683896593125910417939645769592974829633644744713604137025520478484013573524549247689654894675778128769606777228420660797365135003169993427764457208331) (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35150117052683896593125910417939645769592974829633644744713604137025520478484013573524549247689654894675778128769606777228420660797365135003169993427764457208331 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720) * (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 : Int) = (18118263602931436212497594582734350045884191251910807634311233337631780843646132171528298478338234068972953753683862627600083065058002902845860758225332873883881393054786941413 : Int) * 108266511126775056131280560981795885862779603107769648936180735717684312965935074903804858042693290958844284557732462967980931013743258453856624938601425896734720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogUp - q11EdgeS001G005082E0LogDown) / q11EdgeS001G005082E0LogDown)) + ((q11EdgeS001G005082E0LogK : Rat) * L2.hi)) = N3.frac (18118263602931436212497594582734350045884191251910807634311233337631780843646132171528298478338234068972953753683862627600083065058002902845860758225332873883881393054786941413) (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929399545082 : Int) * 10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 ≤ (18118263600861162800668827093400336196065754367472558131213657768257441076861148204013237952860608824989299440924301648080383582220024445764878892174596232928362682459102481947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6496939607287461309393342655197005263280035700224542626050596423899388613074964683338445205177583011624758481345815241535596501109618953069068465457676285101572473547623759872 rfl
  have hInt115 : (18118263600861162800668827093400336196065754367472558131213657768257441076861148204013237952860608824989299440924301648080383582220024445764878892174596232928362682459102481947 : Int) * 1099511627776 < ((1929399545082 : Int)+1) * 10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828159491564224799317953519977315516785462948206248173679774642926889402627766916832153591923751651656137186467720731820739235522085229923544844269174786898427526452376240127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogK : Rat) * L2.lo))) = N3.frac (1929399545082) 1099511627776 := root129_rdn_cert (1929399545082 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929399545304 : Int)-1) * 10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 < (18118263602931436212497594582734350045884191251910807634311233337631780843646132171528298478338234068972953753683862627600083065058002902845860758225332873883881393054786941413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939727742286186465667174119270053733422548903858244327588921518337887459318185208701762925159526585694314993392142163316468123834319505484963716712434870587251101875975487487 rfl
  have hInt119 : (18118263602931436212497594582734350045884191251910807634311233337631780843646132171528298478338234068972953753683862627600083065058002902845860758225332873883881393054786941413 : Int) * 1099511627776 ≤ (1929399545304 : Int) * 10325099098851686108711296175174320780065498648430790799730371066826278015702731600170598797101334663280895667813535973356335736631704182992613309726851072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9385371356565499643044122055904267046642949744572546472141449548488390556384546391468835871941808077586580674421393810039867612797384677507649593014416201412748898124024512512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogUp - q11EdgeS001G005082E0LogDown) / q11EdgeS001G005082E0LogDown)) + ((q11EdgeS001G005082E0LogK : Rat) * L2.hi))) = N3.frac (1929399545304) 1099511627776 := root129_rup_cert (1929399545304 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082E0LogPositive.lo = N3.frac (964699772541) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G005082E0LogPositive.hi = N3.frac (241174943163) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929399545082 : Int) * 549755813888 = (964699772541 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogK : Rat) * L2.lo))) = q11EdgeS001G005082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929399545304 : Int) * 137438953472 = (241174943163 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082E0LogY * q11EdgeS001G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082E0LogY) * q11EdgeS001G005082E0LogP6) / ((1 : Rat) - (q11EdgeS001G005082E0LogY ^ 2))))) + ((q11EdgeS001G005082E0LogUp - q11EdgeS001G005082E0LogDown) / q11EdgeS001G005082E0LogDown)) + ((q11EdgeS001G005082E0LogK : Rat) * L2.hi))) = q11EdgeS001G005082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082E0LogValue : QI := ⟨((964699772541 : Rat) / 549755813888), ((241174943163 : Rat) / 137438953472)⟩
theorem q11EdgeS001G005082E0LogValue_exact : logI q11EdgeS001G005082E0LogArgument = q11EdgeS001G005082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082E0LogArgument q11EdgeS001G005082E0LogK q11EdgeS001G005082E0LogPositive q11EdgeS001G005082E0LogValue q11EdgeS001G005082E0LogK_exact q11EdgeS001G005082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0LogArgument = N3.frac (144906793600285390531822492105736786664704561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (144906793600285390531822492105736786664704561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144906793600285390531822492105736786664704560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082E0LogPositive.lo = N3.frac (964699772541) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G005082E0LogPositive.hi = N3.frac (241174943163) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G005082E0LogValue.lo = N3.frac (964699772541) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G005082E0LogValue.hi = N3.frac (241174943163) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (964699772541 : Int) * 549755813888 = (964699772541 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G005082E0LogPositive.lo = q11EdgeS001G005082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241174943163 : Int) * 137438953472 = (241174943163 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G005082E0LogPositive.hi = q11EdgeS001G005082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082E0AtanMagnitude : Rat := ((12031084632916449529081 : Rat) / 399745113650000000000)
def q11EdgeS001G005082E0AtanReduced : Rat := ((399745113650000000000 : Rat) / 12031084632916449529081)
def q11EdgeS001G005082E0AtanRatio : Rat := ((399745113650000000000 : Rat) / 12031084632916449529081)
def q11EdgeS001G005082E0AtanDown : Rat := ((18266200181 : Rat) / 549755813888)
def q11EdgeS001G005082E0AtanUp : Rat := ((36532400363 : Rat) / 1099511627776)
def q11EdgeS001G005082E0AtanIndex : Nat := 0
theorem q11EdgeS001G005082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082E0AtanArgument = q11EdgeS001G005082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082E0AtanArgument = N3.frac (12031084632916449529081) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (12031084632916449529081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031084632916449529081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082E0AtanMagnitude = N3.frac (12031084632916449529081) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031084632916449529081 : Int) * 399745113650000000000 = (12031084632916449529081 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082E0AtanArgument = q11EdgeS001G005082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082E0AtanMagnitude = q11EdgeS001G005082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G005082E0AtanMagnitude = N3.frac (12031084632916449529081) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (12031084632916449529081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11631339519266449529080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (12031084632916449529081 : Int) = (399745113650000000000 : Int) * 1 * (12031084632916449529081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082E0AtanMagnitude) = N3.frac (399745113650000000000) (12031084632916449529081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082E0AtanReduced = N3.frac (399745113650000000000) (12031084632916449529081) := rfl
  have hInt14 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 12031084632916449529081 = (399745113650000000000 : Int) * 12031084632916449529081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082E0AtanMagnitude) = q11EdgeS001G005082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082E0AtanIndex_exact : atIdx q11EdgeS001G005082E0AtanReduced = q11EdgeS001G005082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G005082E0AtanReduced = N3.frac (399745113650000000000) (12031084632916449529081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031084632916449529081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031084632916449529080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 12031084632916449529081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8833123723716449529080 rfl
  have hBridge13 : q11EdgeS001G005082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082E0AtanIndex]
theorem q11EdgeS001G005082E0AtanRatio_exact : (q11EdgeS001G005082E0AtanReduced - (q11EdgeS001G005082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082E0AtanReduced * ((q11EdgeS001G005082E0AtanIndex : Rat) / 4)) = q11EdgeS001G005082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G005082E0AtanReduced = N3.frac (399745113650000000000) (12031084632916449529081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 12031084632916449529081) * (12031084632916449529081 : Int) = (399745113650000000000 : Int) * 12031084632916449529081 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082E0AtanReduced - ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (12031084632916449529081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031084632916449529081 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082E0AtanReduced * ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082E0AtanReduced * ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (12031084632916449529081 : Int) = (399745113650000000000 : Int) * 12031084632916449529081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082E0AtanReduced - ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082E0AtanReduced * ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (12031084632916449529081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082E0AtanRatio = N3.frac (399745113650000000000) (12031084632916449529081) := rfl
  have hInt35 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031084632916449529081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 12031084632916449529081 = (399745113650000000000 : Int) * 12031084632916449529081 := rfl
  have hBridge38 : ((q11EdgeS001G005082E0AtanReduced - ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082E0AtanReduced * ((q11EdgeS001G005082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082E0AtanDown_exact : rdn q11EdgeS001G005082E0AtanRatio = q11EdgeS001G005082E0AtanDown := by
  have hBridge1 : q11EdgeS001G005082E0AtanRatio = N3.frac (399745113650000000000) (12031084632916449529081) := rfl
  have hInt2 : 0 < (12031084632916449529081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36532400362 : Int) * 12031084632916449529081 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6004078850446546072678 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((36532400362 : Int)+1) * 12031084632916449529081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6027005782469903456402 rfl
  have hBridge5 : (rdn q11EdgeS001G005082E0AtanRatio) = N3.frac (36532400362) 1099511627776 := root129_rdn_cert (36532400362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36532400362 : Int) * 549755813888 = (18266200181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082E0AtanRatio) = q11EdgeS001G005082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082E0AtanUp_exact : rup q11EdgeS001G005082E0AtanRatio = q11EdgeS001G005082E0AtanUp := by
  have hBridge1 : q11EdgeS001G005082E0AtanRatio = N3.frac (399745113650000000000) (12031084632916449529081) := rfl
  have hInt2 : 0 < (12031084632916449529081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36532400363 : Int)-1) * 12031084632916449529081 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6004078850446546072677 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (36532400363 : Int) * 12031084632916449529081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6027005782469903456403 rfl
  have hBridge5 : (rup q11EdgeS001G005082E0AtanRatio) = N3.frac (36532400363) 1099511627776 := root129_rup_cert (36532400363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082E0AtanUp = N3.frac (36532400363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36532400363 : Int) * 1099511627776 = (36532400363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082E0AtanRatio) = q11EdgeS001G005082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082E0AtanH0 : Rat := ((8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G005082E0AtanH1 : Rat := ((9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G005082E0AtanH2 : Rat := ((19116567577518527677836096110740928205282279895360474632094349903931928717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G005082E0AtanH3 : Rat := ((9035283656348577853279531149435015732497001781519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G005082E0AtanH4 : Rat := ((3321543117318758950547135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082E0AtanP1 : Rat := ((333654069052364432761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082E0AtanP2 : Rat := ((111325037795199973125911142836381290083121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082E0AtanP3 : Rat := ((37144051847776732158393434821099599697619024758465025705527081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082E0AtanP4 : Rat := ((12393264040102702493625124529394667912855063274923585374597742469469798419089100641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082E0AtanP5 : Rat := ((4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082E0AtanP6 : Rat := ((1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082E0AtanH6_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 6 0 = q11EdgeS001G005082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082E0AtanH5_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 5 1 = q11EdgeS001G005082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-333654069052364432761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH6)) = q11EdgeS001G005082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E0AtanDown ^ 2) 5 0 q11EdgeS001G005082E0AtanH6 q11EdgeS001G005082E0AtanH5 q11EdgeS001G005082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b01983e4c20744cd : q11EdgeS001G005082E0AtanH4 = N3.frac (3321543117318758950547135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanH4_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 4 2 = q11EdgeS001G005082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH4 = N3.frac (3321543117318758950547135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b01983e4c20744cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-333654069052364432761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-333654069052364432761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH5) = N3.frac (-333654069052364432761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-333654069052364432761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321543117318758950547135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH5)) = N3.frac (3321543117318758950547135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321543117318758950547135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321543117318758950547135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH5)) = q11EdgeS001G005082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E0AtanDown ^ 2) 4 1 q11EdgeS001G005082E0AtanH5 q11EdgeS001G005082E0AtanH4 q11EdgeS001G005082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3db024d9e7ed568d : q11EdgeS001G005082E0AtanH3 = N3.frac (9035283656348577853279531149435015732497001781519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanH3_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 3 3 = q11EdgeS001G005082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH3 = N3.frac (9035283656348577853279531149435015732497001781519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3db024d9e7ed568d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E0AtanH4 = N3.frac (3321543117318758950547135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b01983e4c20744cd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-333654069052364432761 : Int) * (3321543117318758950547135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1108246376626279015109821856712207374868689735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH4) = N3.frac (-1108246376626279015109821856712207374868689735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1108246376626279015109821856712207374868689735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035283656348577853279531149435015732497001781519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH4)) = N3.frac (9035283656348577853279531149435015732497001781519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035283656348577853279531149435015732497001781519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035283656348577853279531149435015732497001781519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH4)) = q11EdgeS001G005082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E0AtanDown ^ 2) 3 2 q11EdgeS001G005082E0AtanH4 q11EdgeS001G005082E0AtanH3 q11EdgeS001G005082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cecc0779c6832425 : q11EdgeS001G005082E0AtanH2 = N3.frac (19116567577518527677836096110740928205282279895360474632094349903931928717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanH2_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 2 4 = q11EdgeS001G005082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH2 = N3.frac (19116567577518527677836096110740928205282279895360474632094349903931928717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cecc0779c6832425
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E0AtanH3 = N3.frac (9035283656348577853279531149435015732497001781519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3db024d9e7ed568d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-333654069052364432761 : Int) * (9035283656348577853279531149435015732497001781519 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3014659156983028186609427898197269782438835099167379763233448887943959 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH3) = N3.frac (-3014659156983028186609427898197269782438835099167379763233448887943959) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3014659156983028186609427898197269782438835099167379763233448887943959 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19116567577518527677836096110740928205282279895360474632094349903931928717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH3)) = N3.frac (19116567577518527677836096110740928205282279895360474632094349903931928717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19116567577518527677836096110740928205282279895360474632094349903931928717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19116567577518527677836096110740928205282279895360474632094349903931928717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH3)) = q11EdgeS001G005082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E0AtanDown ^ 2) 2 3 q11EdgeS001G005082E0AtanH3 q11EdgeS001G005082E0AtanH2 q11EdgeS001G005082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8573cefea634998 : q11EdgeS001G005082E0AtanH1 = N3.frac (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanH1_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 1 5 = q11EdgeS001G005082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH1 = N3.frac (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8573cefea634998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E0AtanH2 = N3.frac (19116567577518527677836096110740928205282279895360474632094349903931928717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cecc0779c6832425
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-333654069052364432761 : Int) * (19116567577518527677836096110740928205282279895360474632094349903931928717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6378320558553557900133216180241551025298926925580148933374943527085997913597449763822391497637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH2) = N3.frac (-6378320558553557900133216180241551025298926925580148933374943527085997913597449763822391497637) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6378320558553557900133216180241551025298926925580148933374943527085997913597449763822391497637 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH2)) = N3.frac (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH2)) = q11EdgeS001G005082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E0AtanDown ^ 2) 1 4 q11EdgeS001G005082E0AtanH2 q11EdgeS001G005082E0AtanH1 q11EdgeS001G005082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46bb33e363f9db12 : q11EdgeS001G005082E0AtanH0 = N3.frac (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanH0_exact : hsum (-q11EdgeS001G005082E0AtanDown ^ 2) 0 6 = q11EdgeS001G005082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge8 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (-333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082E0AtanH0 = N3.frac (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46bb33e363f9db12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082E0AtanH1 = N3.frac (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a8573cefea634998
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-333654069052364432761 : Int) * (9630594439162739977905531122201917403529871867300724340476129185514569405510776906785088586673243 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3213287022019721761775148359238366791348191889715930402297416194410050278392009103120815335665206036350046553751313923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH1) = N3.frac (-3213287022019721761775148359238366791348191889715930402297416194410050278392009103120815335665206036350046553751313923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3213287022019721761775148359238366791348191889715930402297416194410050278392009103120815335665206036350046553751313923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH1)) = N3.frac (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082E0AtanDown ^ 2)) * q11EdgeS001G005082E0AtanH1)) = q11EdgeS001G005082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082E0AtanDown ^ 2) 0 5 q11EdgeS001G005082E0AtanH1 q11EdgeS001G005082E0AtanH0 q11EdgeS001G005082E0AtanH1_exact hBridge33
theorem q11EdgeS001G005082E0AtanP0_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e106a5788c2dcff : q11EdgeS001G005082E0AtanP1 = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanP1_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP1 = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e106a5788c2dcff
  have hBridge2 : q11EdgeS001G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge10 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (333654069052364432761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0AtanP0 * (q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333654069052364432761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (333654069052364432761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E0AtanP0 * (q11EdgeS001G005082E0AtanDown ^ 2)) = q11EdgeS001G005082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0AtanDown ^ 2) 0 q11EdgeS001G005082E0AtanP0 q11EdgeS001G005082E0AtanP1 q11EdgeS001G005082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac4d428bde68bae6 : q11EdgeS001G005082E0AtanP2 = N3.frac (111325037795199973125911142836381290083121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanP2_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP2 = N3.frac (111325037795199973125911142836381290083121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac4d428bde68bae6
  have hBridge2 : q11EdgeS001G005082E0AtanP1 = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e106a5788c2dcff
  have hBridge3 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge10 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333654069052364432761 : Int) * (333654069052364432761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (111325037795199973125911142836381290083121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0AtanP1 * (q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (111325037795199973125911142836381290083121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111325037795199973125911142836381290083121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (111325037795199973125911142836381290083121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E0AtanP1 * (q11EdgeS001G005082E0AtanDown ^ 2)) = q11EdgeS001G005082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0AtanDown ^ 2) 1 q11EdgeS001G005082E0AtanP1 q11EdgeS001G005082E0AtanP2 q11EdgeS001G005082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_842501998ff864c9 : q11EdgeS001G005082E0AtanP3 = N3.frac (37144051847776732158393434821099599697619024758465025705527081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanP3_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP3 = N3.frac (37144051847776732158393434821099599697619024758465025705527081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_842501998ff864c9
  have hBridge2 : q11EdgeS001G005082E0AtanP2 = N3.frac (111325037795199973125911142836381290083121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac4d428bde68bae6
  have hBridge3 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge10 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111325037795199973125911142836381290083121 : Int) * (333654069052364432761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (37144051847776732158393434821099599697619024758465025705527081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0AtanP2 * (q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (37144051847776732158393434821099599697619024758465025705527081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37144051847776732158393434821099599697619024758465025705527081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (37144051847776732158393434821099599697619024758465025705527081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E0AtanP2 * (q11EdgeS001G005082E0AtanDown ^ 2)) = q11EdgeS001G005082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0AtanDown ^ 2) 2 q11EdgeS001G005082E0AtanP2 q11EdgeS001G005082E0AtanP3 q11EdgeS001G005082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aed6b32c275eba1d : q11EdgeS001G005082E0AtanP4 = N3.frac (12393264040102702493625124529394667912855063274923585374597742469469798419089100641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanP4_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP4 = N3.frac (12393264040102702493625124529394667912855063274923585374597742469469798419089100641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aed6b32c275eba1d
  have hBridge2 : q11EdgeS001G005082E0AtanP3 = N3.frac (37144051847776732158393434821099599697619024758465025705527081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_842501998ff864c9
  have hBridge3 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge10 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37144051847776732158393434821099599697619024758465025705527081 : Int) * (333654069052364432761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12393264040102702493625124529394667912855063274923585374597742469469798419089100641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0AtanP3 * (q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (12393264040102702493625124529394667912855063274923585374597742469469798419089100641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12393264040102702493625124529394667912855063274923585374597742469469798419089100641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12393264040102702493625124529394667912855063274923585374597742469469798419089100641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E0AtanP3 * (q11EdgeS001G005082E0AtanDown ^ 2)) = q11EdgeS001G005082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0AtanDown ^ 2) 3 q11EdgeS001G005082E0AtanP3 q11EdgeS001G005082E0AtanP4 q11EdgeS001G005082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8790ef4588d68514 : q11EdgeS001G005082E0AtanP5 = N3.frac (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanP5_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP5 = N3.frac (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8790ef4588d68514
  have hBridge2 : q11EdgeS001G005082E0AtanP4 = N3.frac (12393264040102702493625124529394667912855063274923585374597742469469798419089100641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aed6b32c275eba1d
  have hBridge3 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge10 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12393264040102702493625124529394667912855063274923585374597742469469798419089100641 : Int) * (333654069052364432761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0AtanP4 * (q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E0AtanP4 * (q11EdgeS001G005082E0AtanDown ^ 2)) = q11EdgeS001G005082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0AtanDown ^ 2) 4 q11EdgeS001G005082E0AtanP4 q11EdgeS001G005082E0AtanP5 q11EdgeS001G005082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a1c570a06a57309 : q11EdgeS001G005082E0AtanP6 = N3.frac (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanP6_exact : (q11EdgeS001G005082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G005082E0AtanP6 = N3.frac (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a1c570a06a57309
  have hBridge2 : q11EdgeS001G005082E0AtanP5 = N3.frac (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8790ef4588d68514
  have hBridge3 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18266200181 : Int) * (18266200181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (333654069052364432761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082E0AtanDown ^ 2) = (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanDown) := pow_two q11EdgeS001G005082E0AtanDown
  have hBridge10 : (q11EdgeS001G005082E0AtanDown ^ 2) = N3.frac (333654069052364432761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4135062975820612106411746532126060920587568124885343092701562556913872998103791057056773538383606499801 : Int) * (333654069052364432761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082E0AtanP5 * (q11EdgeS001G005082E0AtanDown ^ 2)) = N3.frac (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082E0AtanP5 * (q11EdgeS001G005082E0AtanDown ^ 2)) = q11EdgeS001G005082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082E0AtanDown ^ 2) 5 q11EdgeS001G005082E0AtanP5 q11EdgeS001G005082E0AtanP6 q11EdgeS001G005082E0AtanP5_exact hBridge19
def q11EdgeS001G005082E0AtanSeries : QI := ⟨((626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Rat) / (45045 * 2 ^ 507)), ((626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082E0AtanShifted : QI := ⟨((626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Rat) / (45045 * 2 ^ 507)), ((626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082E0AtanPositive : QI := ⟨((553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471 : Rat) / (859165191650390625 * 2 ^ 507)), ((553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G005082E0AtanValue : QI := ⟨((422647465115 : Rat) / 274877906944), ((845294930231 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a9ad65baacc51cb4 : q11EdgeS001G005082E0AtanSeries.lo = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac370cbe03c0c21d : q11EdgeS001G005082E0AtanSeries.hi = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanSeries_exact : atser q11EdgeS001G005082E0AtanRatio = q11EdgeS001G005082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082E0AtanRatio q11EdgeS001G005082E0AtanDown q11EdgeS001G005082E0AtanUp q11EdgeS001G005082E0AtanH0 q11EdgeS001G005082E0AtanP6 q11EdgeS001G005082E0AtanSeries
    q11EdgeS001G005082E0AtanDown_exact q11EdgeS001G005082E0AtanUp_exact q11EdgeS001G005082E0AtanH0_exact q11EdgeS001G005082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0AtanDown = N3.frac (18266200181) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082E0AtanUp = N3.frac (36532400363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082E0AtanH0 = N3.frac (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_46bb33e363f9db12
  have hBridge7 : q11EdgeS001G005082E0AtanP6 = N3.frac (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a1c570a06a57309
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18266200181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18266200181 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18266200181 : Int) * (8734575607090419988353224784248609430623134788728701522681916129131121209768829416084106869347613686468927776576688202237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (159547506535193214474623692445975635530646611620663604513507392003361705614612330848233637208100724471696805803381029600082054004897 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanH0) = N3.frac (159547506535193214474623692445975635530646611620663604513507392003361705614612330848233637208100724471696805803381029600082054004897) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18266200181 : Int) * (1379680587670326070534799231284559925358018019134592353028985948984544570717710908790103102399660524063743755452512024380561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) = N3.frac (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) / (13 : Rat)) = N3.frac (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((159547506535193214474623692445975635530646611620663604513507392003361705614612330848233637208100724471696805803381029600082054004897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanH0) - ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) / (13 : Rat))) = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((159547506535193214474623692445975635530646611620663604513507392003361705614612330848233637208100724471696805803381029600082054004897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (25201521800225896437931768485288689371079975230917552302259279039587944803846418302047455780061340598991711041384294876644879751081541 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (626863575342968799637749443669015232870342746761984645447330996696796896801086031597967085038671345879789261908107805590279427012354924606806792148128007149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanH0) + ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) / (13 : Rat))) = N3.frac (626863575342968799637749443669015232870342746761984645447330996696796896801086031597967085038671345879789261908107805590279427012354924606806792148128007149) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36532400363 : Int) * 549755813888 - (18266200181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082E0AtanUp - q11EdgeS001G005082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((626863575342968799637749443669015232870342746761984645447330996696796896801086031597967085038671345879789261908107805590279427012354924606806792148128007149 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanH0) + ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G005082E0AtanUp - q11EdgeS001G005082E0AtanDown)) = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082E0AtanSeries.lo = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9ad65baacc51cb4
  have hBridge52 : q11EdgeS001G005082E0AtanSeries.hi = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac370cbe03c0c21d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanH0) - ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) / (13 : Rat))) = q11EdgeS001G005082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanH0) + ((q11EdgeS001G005082E0AtanDown * q11EdgeS001G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G005082E0AtanUp - q11EdgeS001G005082E0AtanDown)) = q11EdgeS001G005082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d578d56bb661ae0 : q11EdgeS001G005082E0AtanShifted.lo = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99f69470ba54de9f : q11EdgeS001G005082E0AtanShifted.hi = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanShifted_exact : atanS q11EdgeS001G005082E0AtanReduced = q11EdgeS001G005082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082E0AtanReduced q11EdgeS001G005082E0AtanRatio q11EdgeS001G005082E0AtanIndex q11EdgeS001G005082E0AtanSeries q11EdgeS001G005082E0AtanShifted
    q11EdgeS001G005082E0AtanIndex_exact q11EdgeS001G005082E0AtanRatio_exact q11EdgeS001G005082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0AtanSeries.lo = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9ad65baacc51cb4
  have hBridge5 : q11EdgeS001G005082E0AtanSeries.hi = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac370cbe03c0c21d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082E0AtanSeries.lo) = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082E0AtanSeries.hi) = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082E0AtanShifted.lo = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d578d56bb661ae0
  have hBridge17 : q11EdgeS001G005082E0AtanShifted.hi = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99f69470ba54de9f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082E0AtanSeries.lo) = q11EdgeS001G005082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082E0AtanSeries.hi) = q11EdgeS001G005082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_00b7ff6a08d1e43d : q11EdgeS001G005082E0AtanPositive.lo = N3.frac (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18f1f510104a956c : q11EdgeS001G005082E0AtanPositive.hi = N3.frac (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082E0AtanPositive_exact : atanP q11EdgeS001G005082E0AtanMagnitude = q11EdgeS001G005082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082E0AtanMagnitude q11EdgeS001G005082E0AtanReduced q11EdgeS001G005082E0AtanShifted q11EdgeS001G005082E0AtanPositive
    q11EdgeS001G005082E0AtanReduced_exact q11EdgeS001G005082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0AtanMagnitude = N3.frac (12031084632916449529081) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (12031084632916449529081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11631339519266449529080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082E0AtanShifted.lo = N3.frac (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d578d56bb661ae0
  have hBridge24 : q11EdgeS001G005082E0AtanShifted.hi = N3.frac (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99f69470ba54de9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (626863575360134224863455482495014262071518671596267556010849505667799182597756547952353845580458356184048904955091985779776956471379027886161472422984188909 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082E0AtanShifted.hi) = N3.frac (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (626863575342968799463102897593449770555475591158934028105746768346538259346429227853622627548015667046600393352282715239266869495561761111657775473132928019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082E0AtanShifted.lo) = N3.frac (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082E0AtanPositive.lo = N3.frac (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00b7ff6a08d1e43d
  have hBridge46 : q11EdgeS001G005082E0AtanPositive.hi = N3.frac (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18f1f510104a956c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082E0AtanShifted.hi) = q11EdgeS001G005082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082E0AtanShifted.lo) = q11EdgeS001G005082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082E0AtanValue_exact : atanI q11EdgeS001G005082E0AtanArgument = q11EdgeS001G005082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082E0AtanArgument q11EdgeS001G005082E0AtanMagnitude q11EdgeS001G005082E0AtanPositive q11EdgeS001G005082E0AtanValue
    q11EdgeS001G005082E0AtanMagnitude_exact q11EdgeS001G005082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0AtanArgument = N3.frac (12031084632916449529081) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (12031084632916449529081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031084632916449529081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082E0AtanPositive.lo = N3.frac (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00b7ff6a08d1e43d
  have hBridge10 : q11EdgeS001G005082E0AtanPositive.hi = N3.frac (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18f1f510104a956c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1690589860460 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133497601170412433282930663413219306927447399129401862681318624587680929295127400289515524503697294508116712756732514716262953499326414907679283497626705742201263275114496 rfl
  have hInt13 : (553506733647714650068320166800931849723780733685237854730329739999259009833501082751973376607425641130807827612345885754877404009191094479273440469925745765584196038382471 : Int) * 1099511627776 < ((1690589860460 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226487457258986274077284497459825624253213345411637818574235232042910737841221636147781597832289894844572961770918714284250208905725849570072629405848494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G005082E0AtanPositive.lo) = N3.frac (1690589860460) 1099511627776 := root129_rdn_cert (1690589860460 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1690589860462 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133497606812054755081306481171404375565512169540953303021047875004276263877403950699294374221802788890983122300094183949268351202919744764134397185443647210190240871350271 rfl
  have hInt17 : (553506733648042054576810166725753336888436024738423070076561693954684791645298858598288780355408310406955046859028134753637275854726255889597808363056263376310663122431097 : Int) * 1099511627776 ≤ (1690589860462 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226487451617343952278908679701640555615148575000086378234505981626315403258945085738002748114184400461706552227557045051244811202132519713617515718031552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G005082E0AtanPositive.hi) = N3.frac (1690589860462) 1099511627776 := root129_rup_cert (1690589860462 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082E0AtanValue.lo = N3.frac (422647465115) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G005082E0AtanValue.hi = N3.frac (845294930231) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690589860460 : Int) * 274877906944 = (422647465115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082E0AtanPositive.lo) = q11EdgeS001G005082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690589860462 : Int) * 549755813888 = (845294930231 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082E0AtanPositive.hi) = q11EdgeS001G005082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082E0 : EV := ⟨⟨((-23624400161 : Rat) / 137438953472), ((-47248800255 : Rat) / 274877906944)⟩, ⟨((964699772541 : Rat) / 1099511627776), ((241174943163 : Rat) / 274877906944)⟩, ⟨((422647465115 : Rat) / 274877906944), ((845294930231 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G005082E0AtU_exact : edge q11EdgeS001G005082E0U q11EdgeS001G005082Y = q11EdgeS001G005082E0 := by
  refine q11Edge082_exact q11EdgeS001G005082E0U q11EdgeS001G005082Y q11EdgeS001G005082E0LogArgument q11EdgeS001G005082E0AtanArgument q11EdgeS001G005082E0LogValue q11EdgeS001G005082E0AtanValue q11EdgeS001G005082E0
    q11EdgeS001G005082E0LogArgument_exact q11EdgeS001G005082E0AtanArgument_exact q11EdgeS001G005082E0LogValue_exact q11EdgeS001G005082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082E0U = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (12031084632916449529081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031084632916449529081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082E0LogValue.lo = N3.frac (964699772541) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G005082E0LogValue.hi = N3.frac (241174943163) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (964699772541 : Int) * (1099511627776 : Int) = (964699772541 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) = N3.frac (964699772541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (241174943163 : Int) * (274877906944 : Int) = (241174943163 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) = N3.frac (241174943163) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082E0AtanValue.lo = N3.frac (422647465115) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G005082E0AtanValue.hi = N3.frac (845294930231) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((964699772541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134811855235 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134811855235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100851783238113379592012038144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031084632916449529081 : Int) * (-134811855235 : Int) * (1100851783238113379592012038144000 : Int) = (-324386567970553101952930338917807 : Int) * 5006094321461720845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) - (1 : Rat))) = N3.frac (-324386567970553101952930338917807) (1100851783238113379592012038144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150101139136940194515648512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (422647465115 : Int) * (2150101139136940194515648512 : Int) = (263986342150437633312109375 : Int) * 1001218864292344169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.lo) = N3.frac (263986342150437633312109375) (2150101139136940194515648512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100851783238113379592012038144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150101139136940194515648512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100851783238113379592012038144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-324386567970553101952930338917807 : Int) * 2150101139136940194515648512 + (263986342150437633312109375 : Int) * 1100851783238113379592012038144000) * (1100851783238113379592012038144000 : Int) = (-189225560789529033697130338917807 : Int) * 1100851783238113379592012038144000 * 2150101139136940194515648512 := rfl
  have hBridge57 : ((q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.lo)) = N3.frac (-189225560789529033697130338917807) (1100851783238113379592012038144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((241174943163 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33702963781 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) - (1 : Rat)) = N3.frac (-33702963781) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031084632916449529081 : Int) * (-33702963781 : Int) * (1376064729047641724490015047680000 : Int) = (-405483209629328778877731449215261 : Int) * 5006094321461720845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) - (1 : Rat))) = N3.frac (-405483209629328778877731449215261) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (845294930231 : Int) * (4300202278273880389031297024 : Int) = (527972684301499868364296875 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.hi) = N3.frac (527972684301499868364296875) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-405483209629328778877731449215261 : Int) * 4300202278273880389031297024 + (527972684301499868364296875 : Int) * 1376064729047641724490015047680000) * (1376064729047641724490015047680000 : Int) = (-236531950652848821001156449215261 : Int) * 1376064729047641724490015047680000 * 4300202278273880389031297024 := rfl
  have hBridge77 : ((q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.hi)) = N3.frac (-236531950652848821001156449215261) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100851783238113379592012038144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-188995201288 : Int) * 1100851783238113379592012038144000 ≤ (-189225560789529033697130338917807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 819475032614132142391877087264768 rfl
  have hInt80 : (-189225560789529033697130338917807 : Int) * 1099511627776 < ((-188995201288 : Int)+1) * 1100851783238113379592012038144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281376750623981237200134950879231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.lo))) = N3.frac (-188995201288) 1099511627776 := root129_rdn_cert (-188995201288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376064729047641724490015047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-188995201020 : Int)-1) * 1376064729047641724490015047680000 < (-236531950652848821001156449215261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920632535353511188484599750590463 rfl
  have hInt84 : (-236531950652848821001156449215261 : Int) * 1099511627776 ≤ (-188995201020 : Int) * 1376064729047641724490015047680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455432193694130536005415297089536 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.hi))) = N3.frac (-188995201020) 1099511627776 := root129_rup_cert (-188995201020 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082E0.g.lo = N3.frac (-23624400161) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-188995201288 : Int) * 137438953472 = (-23624400161 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.lo))) = q11EdgeS001G005082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082E0.g.hi = N3.frac (-47248800255) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-188995201020 : Int) * 274877906944 = (-47248800255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082E0AtanValue.hi))) = q11EdgeS001G005082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082E0.l.lo = N3.frac (964699772541) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964699772541 : Int) * 1099511627776 = (964699772541 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.lo) = q11EdgeS001G005082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082E0.l.hi = N3.frac (241174943163) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (241174943163 : Int) * 274877906944 = (241174943163 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082E0LogValue.hi) = q11EdgeS001G005082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082E0.a.lo = N3.frac (422647465115) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422647465115 : Int) * 274877906944 = (422647465115 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G005082E0AtanValue.lo = q11EdgeS001G005082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082E0.a.hi = N3.frac (845294930231) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (845294930231 : Int) * 549755813888 = (845294930231 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G005082E0AtanValue.hi = q11EdgeS001G005082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082E0_exact : edge (q11EdgeS001G005082X) q11EdgeS001G005082Y = q11EdgeS001G005082E0 := by
  rw [q11EdgeS001G005082E0U_exact]
  exact q11EdgeS001G005082E0AtU_exact

end Li2Lean.P0.Q11Data
end
