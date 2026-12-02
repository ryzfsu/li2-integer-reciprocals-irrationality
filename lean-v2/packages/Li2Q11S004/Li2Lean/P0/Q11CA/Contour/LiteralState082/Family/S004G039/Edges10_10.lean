/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082F01U : Rat := ((22465982119908064830061 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082F01LogArgument : Rat := ((561714335553982796011533481094111712809263721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082F01AtanArgument : Rat := ((22465982119908064830061 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082F01U_exact : q11EdgeS004G039082X + frequencyEdge 1 = q11EdgeS004G039082F01U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 2 + (3 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (22465982119908064830061 : Int) * 7173642109874103445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G039082X + frequencyEdge 1) = N3.frac (22465982119908064830061) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082F01U = N3.frac (22465982119908064830061) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22465982119908064830061 : Int) * 7173642109874103445000 = (22465982119908064830061 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X + frequencyEdge 1) = q11EdgeS004G039082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082F01LogArgument_exact : q11EdgeS004G039082F01U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082F01LogArgument := by
  have hBridge1 : q11EdgeS004G039082F01U = N3.frac (22465982119908064830061) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22465982119908064830061 : Int) * (22465982119908064830061 : Int) * (51461141120558978443111987842560868025000000 : Int) = (504720352612028866631910981094111712809263721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082F01U * q11EdgeS004G039082F01U) = N3.frac (504720352612028866631910981094111712809263721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01U ^ 2) = (q11EdgeS004G039082F01U * q11EdgeS004G039082F01U) := pow_two q11EdgeS004G039082F01U
  have hBridge8 : (q11EdgeS004G039082F01U ^ 2) = N3.frac (504720352612028866631910981094111712809263721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((504720352612028866631910981094111712809263721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (561714335553982796011533481094111712809263721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082F01U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (561714335553982796011533481094111712809263721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082F01LogArgument = N3.frac (561714335553982796011533481094111712809263721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (561714335553982796011533481094111712809263721 : Int) * 51461141120558978443111987842560868025000000 = (561714335553982796011533481094111712809263721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082F01U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082F01AtanArgument_exact : q11EdgeS004G039082F01U / q11EdgeS004G039082Y = q11EdgeS004G039082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G039082F01U = N3.frac (22465982119908064830061) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22465982119908064830061 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (22465982119908064830061 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082F01U / q11EdgeS004G039082Y) = N3.frac (22465982119908064830061) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082F01AtanArgument = N3.frac (22465982119908064830061) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22465982119908064830061 : Int) * 7549435935350000000000 = (22465982119908064830061 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082F01U / q11EdgeS004G039082Y) = q11EdgeS004G039082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082F01LogK : Int := 4
def q11EdgeS004G039082F01LogDown : Rat := ((750094428025 : Rat) / 1099511627776)
def q11EdgeS004G039082F01LogUp : Rat := ((375047214013 : Rat) / 549755813888)
def q11EdgeS004G039082F01LogY : Rat := ((-349417199751 : Rat) / 1849606055801)
theorem q11EdgeS004G039082F01LogK_exact : logRed q11EdgeS004G039082F01LogArgument = q11EdgeS004G039082F01LogK := by
  have hBridge1 : q11EdgeS004G039082F01LogArgument = N3.frac (561714335553982796011533481094111712809263721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11685135744484151022811375822252534738486681 : Int) * 561714335553982796011533481094111712809263721 + (-127546885235095871538831635884928513618957815 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082F01LogArgument.num = (561714335553982796011533481094111712809263721 : Int) ∧ q11EdgeS004G039082F01LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (11685135744484151022811375822252534738486681) (-127546885235095871538831635884928513618957815) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 561714335553982796011533481094111712809263721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (561714335553982796011533481094111712809263721 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 561714335553982796011533481094111712809263721 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (411689128964471827544895902740486944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (561714335553982796011533481094111712809263721 : Int) * 1 * (411689128964471827544895902740486944200000000 : Int) = (561714335553982796011533481094111712809263721 : Int) * 51461141120558978443111987842560868025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082F01LogArgument / pow2z (3 : Int)) = N3.frac (561714335553982796011533481094111712809263721) (411689128964471827544895902740486944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (411689128964471827544895902740486944200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411689128964471827544895902740486944199999999 rfl
  have hInt41 : (4 : Int) * 411689128964471827544895902740486944200000000 < (561714335553982796011533481094111712809263721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38386490804061077855016832320387361627791162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 145 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G039082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 561714335553982796011533481094111712809263721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G039082F01LogDown_exact : rdn (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK) = q11EdgeS004G039082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogArgument = N3.frac (561714335553982796011533481094111712809263721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823378257928943655089791805480973888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (561714335553982796011533481094111712809263721 : Int) * 1 * (823378257928943655089791805480973888400000000 : Int) = (561714335553982796011533481094111712809263721 : Int) * 51461141120558978443111987842560868025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK) = N3.frac (561714335553982796011533481094111712809263721) (823378257928943655089791805480973888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823378257928943655089791805480973888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750094428025 : Int) * 823378257928943655089791805480973888400000000 ≤ (561714335553982796011533481094111712809263721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641982705510673919127321960342801278772714496 rfl
  have hInt18 : (561714335553982796011533481094111712809263721 : Int) * 1099511627776 < ((750094428025 : Int)+1) * 823378257928943655089791805480973888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181395552418269735962469845138172609627285503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK)) = N3.frac (750094428025) 1099511627776 := root129_rdn_cert (750094428025 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F01LogDown = N3.frac (750094428025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750094428025 : Int) * 1099511627776 = (750094428025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK)) = q11EdgeS004G039082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F01LogUp_exact : rup (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK) = q11EdgeS004G039082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G039082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogArgument = N3.frac (561714335553982796011533481094111712809263721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823378257928943655089791805480973888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (561714335553982796011533481094111712809263721 : Int) * 1 * (823378257928943655089791805480973888400000000 : Int) = (561714335553982796011533481094111712809263721 : Int) * 51461141120558978443111987842560868025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK) = N3.frac (561714335553982796011533481094111712809263721) (823378257928943655089791805480973888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823378257928943655089791805480973888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750094428026 : Int)-1) * 823378257928943655089791805480973888400000000 < (561714335553982796011533481094111712809263721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641982705510673919127321960342801278772714495 rfl
  have hInt18 : (561714335553982796011533481094111712809263721 : Int) * 1099511627776 ≤ (750094428026 : Int) * 823378257928943655089791805480973888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181395552418269735962469845138172609627285504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK)) = N3.frac (750094428026) 1099511627776 := root129_rup_cert (750094428026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F01LogUp = N3.frac (375047214013) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750094428026 : Int) * 549755813888 = (375047214013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082F01LogArgument / pow2z q11EdgeS004G039082F01LogK)) = q11EdgeS004G039082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F01LogY_exact : logCoordinate q11EdgeS004G039082F01LogDown = q11EdgeS004G039082F01LogY := by
  have hBridge1 : q11EdgeS004G039082F01LogDown = N3.frac (750094428025) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750094428025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349417199751 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082F01LogDown - (1 : Rat)) = N3.frac (-349417199751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750094428025 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849606055801 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082F01LogDown + (1 : Rat)) = N3.frac (1849606055801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349417199751 : Int) * 1099511627776 * (1849606055801 : Int) = (-349417199751 : Int) * 1099511627776 * (1849606055801 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082F01LogDown - (1 : Rat)) / (q11EdgeS004G039082F01LogDown + (1 : Rat))) = N3.frac (-349417199751) (1849606055801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082F01LogDown = ((q11EdgeS004G039082F01LogDown - (1 : Rat)) / (q11EdgeS004G039082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082F01LogDown = N3.frac (-349417199751) (1849606055801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt23 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349417199751 : Int) * 1849606055801 = (-349417199751 : Int) * 1849606055801 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082F01LogDown = q11EdgeS004G039082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082F01LogH0 : Rat := ((26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316 : Rat) / 25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055)
def q11EdgeS004G039082F01LogH1 : Rat := ((7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783 : Rat) / 22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165)
def q11EdgeS004G039082F01LogH2 : Rat := ((451969008078862063558498774274570911304675248657360447124765976184497404576 : Rat) / 2202105499414403815413223591861710010445200498029274811754108869901951414055)
def q11EdgeS004G039082F01LogH3 : Rat := ((18916673169925168109507668341639626741319900338353 : Rat) / 128738854295260136120989644510532476833576294695211)
def q11EdgeS004G039082F01LogH4 : Rat := ((38730299593549523293425620 : Rat) / 338683213603917460649408499)
def q11EdgeS004G039082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F01LogP1 : Rat := ((122092379481830234462001 : Rat) / 3421042561655731925751601)
def q11EdgeS004G039082F01LogP2 : Rat := ((14906549127535240431347349222464856089912924001 : Rat) / 11703532208660012374635422228230225166688754063201)
def q11EdgeS004G039082F01LogP3 : Rat := ((1819976052843577971739825385667297349572973148835343568421907035386001 : Rat) / 40038281807534614825694974397485636553549099964168632940983797634580934801)
def q11EdgeS004G039082F01LogP4 : Rat := ((222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001 : Rat) / 136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401)
def q11EdgeS004G039082F01LogP5 : Rat := ((27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001 : Rat) / 468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001)
def q11EdgeS004G039082F01LogP6 : Rat := ((3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001 : Rat) / 1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601)
theorem q11EdgeS004G039082F01LogH6_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 6 0 = q11EdgeS004G039082F01LogH6 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082F01LogH5_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 5 1 = q11EdgeS004G039082F01LogH5 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122092379481830234462001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3421042561655731925751601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH6)) = q11EdgeS004G039082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 5 0 q11EdgeS004G039082F01LogH6 q11EdgeS004G039082F01LogH5 q11EdgeS004G039082F01LogH6_exact hBridge32
theorem q11EdgeS004G039082F01LogH4_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 4 2 = q11EdgeS004G039082F01LogH4 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH4 = N3.frac (38730299593549523293425620) (338683213603917460649408499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37631468178213051183267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122092379481830234462001 : Int) * (1 : Int) * (37631468178213051183267611 : Int) = (122092379481830234462001 : Int) * 3421042561655731925751601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH5) = N3.frac (122092379481830234462001) (37631468178213051183267611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37631468178213051183267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338683213603917460649408499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37631468178213051183267611 + (122092379481830234462001 : Int) * 9) * (338683213603917460649408499 : Int) = (38730299593549523293425620 : Int) * 9 * 37631468178213051183267611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH5)) = N3.frac (38730299593549523293425620) (338683213603917460649408499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338683213603917460649408499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338683213603917460649408499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38730299593549523293425620 : Int) * 338683213603917460649408499 = (38730299593549523293425620 : Int) * 338683213603917460649408499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH5)) = q11EdgeS004G039082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 4 1 q11EdgeS004G039082F01LogH5 q11EdgeS004G039082F01LogH4 q11EdgeS004G039082F01LogH5_exact hBridge32
theorem q11EdgeS004G039082F01LogH3_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 3 3 = q11EdgeS004G039082F01LogH3 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH3 = N3.frac (18916673169925168109507668341639626741319900338353) (128738854295260136120989644510532476833576294695211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F01LogH4 = N3.frac (38730299593549523293425620) (338683213603917460649408499) := rfl
  have hInt19 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338683213603917460649408499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128738854295260136120989644510532476833576294695211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122092379481830234462001 : Int) * (38730299593549523293425620 : Int) * (128738854295260136120989644510532476833576294695211 : Int) = (525408270602291520794861982992130050809001096180 : Int) * 3421042561655731925751601 * 338683213603917460649408499 := rfl
  have hBridge23 : ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH4) = N3.frac (525408270602291520794861982992130050809001096180) (128738854295260136120989644510532476833576294695211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128738854295260136120989644510532476833576294695211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128738854295260136120989644510532476833576294695211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128738854295260136120989644510532476833576294695211 + (525408270602291520794861982992130050809001096180 : Int) * 7) * (128738854295260136120989644510532476833576294695211 : Int) = (18916673169925168109507668341639626741319900338353 : Int) * 7 * 128738854295260136120989644510532476833576294695211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH4)) = N3.frac (18916673169925168109507668341639626741319900338353) (128738854295260136120989644510532476833576294695211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128738854295260136120989644510532476833576294695211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128738854295260136120989644510532476833576294695211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18916673169925168109507668341639626741319900338353 : Int) * 128738854295260136120989644510532476833576294695211 = (18916673169925168109507668341639626741319900338353 : Int) * 128738854295260136120989644510532476833576294695211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH4)) = q11EdgeS004G039082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 3 2 q11EdgeS004G039082F01LogH4 q11EdgeS004G039082F01LogH3 q11EdgeS004G039082F01LogH4_exact hBridge32
theorem q11EdgeS004G039082F01LogH2_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 2 4 = q11EdgeS004G039082F01LogH2 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH2 = N3.frac (451969008078862063558498774274570911304675248657360447124765976184497404576) (2202105499414403815413223591861710010445200498029274811754108869901951414055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F01LogH3 = N3.frac (18916673169925168109507668341639626741319900338353) (128738854295260136120989644510532476833576294695211) := rfl
  have hInt19 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128738854295260136120989644510532476833576294695211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (440421099882880763082644718372342002089040099605854962350821773980390282811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122092379481830234462001 : Int) * (18916673169925168109507668341639626741319900338353 : Int) * (440421099882880763082644718372342002089040099605854962350821773980390282811 : Int) = (2309581639196260095170811180445781843127029810301096954788840440821424353 : Int) * 3421042561655731925751601 * 128738854295260136120989644510532476833576294695211 := rfl
  have hBridge23 : ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH3) = N3.frac (2309581639196260095170811180445781843127029810301096954788840440821424353) (440421099882880763082644718372342002089040099605854962350821773980390282811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (440421099882880763082644718372342002089040099605854962350821773980390282811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2202105499414403815413223591861710010445200498029274811754108869901951414055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 440421099882880763082644718372342002089040099605854962350821773980390282811 + (2309581639196260095170811180445781843127029810301096954788840440821424353 : Int) * 5) * (2202105499414403815413223591861710010445200498029274811754108869901951414055 : Int) = (451969008078862063558498774274570911304675248657360447124765976184497404576 : Int) * 5 * 440421099882880763082644718372342002089040099605854962350821773980390282811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH3)) = N3.frac (451969008078862063558498774274570911304675248657360447124765976184497404576) (2202105499414403815413223591861710010445200498029274811754108869901951414055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2202105499414403815413223591861710010445200498029274811754108869901951414055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2202105499414403815413223591861710010445200498029274811754108869901951414055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (451969008078862063558498774274570911304675248657360447124765976184497404576 : Int) * 2202105499414403815413223591861710010445200498029274811754108869901951414055 = (451969008078862063558498774274570911304675248657360447124765976184497404576 : Int) * 2202105499414403815413223591861710010445200498029274811754108869901951414055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH3)) = q11EdgeS004G039082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 2 3 q11EdgeS004G039082F01LogH3 q11EdgeS004G039082F01LogH2 q11EdgeS004G039082F01LogH3_exact hBridge32
theorem q11EdgeS004G039082F01LogH1_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 1 5 = q11EdgeS004G039082F01LogH1 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH1 = N3.frac (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783) (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F01LogH2 = N3.frac (451969008078862063558498774274570911304675248657360447124765976184497404576) (2202105499414403815413223591861710010445200498029274811754108869901951414055) := rfl
  have hInt19 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2202105499414403815413223591861710010445200498029274811754108869901951414055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7533496638752826908808623792041826270388073165744400290120387728747023098145869737576933790630152055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122092379481830234462001 : Int) * (451969008078862063558498774274570911304675248657360447124765976184497404576 : Int) * (7533496638752826908808623792041826270388073165744400290120387728747023098145869737576933790630152055 : Int) = (55181971648390822084902453259323051088905469588144648798221827466042432476313143686460736195516576 : Int) * 3421042561655731925751601 * 2202105499414403815413223591861710010445200498029274811754108869901951414055 := rfl
  have hBridge23 : ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH2) = N3.frac (55181971648390822084902453259323051088905469588144648798221827466042432476313143686460736195516576) (7533496638752826908808623792041826270388073165744400290120387728747023098145869737576933790630152055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7533496638752826908808623792041826270388073165744400290120387728747023098145869737576933790630152055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7533496638752826908808623792041826270388073165744400290120387728747023098145869737576933790630152055 + (55181971648390822084902453259323051088905469588144648798221827466042432476313143686460736195516576 : Int) * 3) * (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 : Int) = (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783 : Int) * 3 * 7533496638752826908808623792041826270388073165744400290120387728747023098145869737576933790630152055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH2)) = N3.frac (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783) (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783 : Int) * 22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 = (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783 : Int) * 22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH2)) = q11EdgeS004G039082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 1 4 q11EdgeS004G039082F01LogH2 q11EdgeS004G039082F01LogH1 q11EdgeS004G039082F01LogH2_exact hBridge32
theorem q11EdgeS004G039082F01LogH0_exact : hsum (q11EdgeS004G039082F01LogY ^ 2) 0 6 = q11EdgeS004G039082F01LogH0 := by
  have hBridge1 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt2 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge6 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge8 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F01LogH0 = N3.frac (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316) (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F01LogH1 = N3.frac (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783) (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165) := rfl
  have hInt19 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122092379481830234462001 : Int) * (7699042553697999375063331151819795423654789574508834236515053211145150395574809168636315999216701783 : Int) * (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) = (313331475037618490007741779686712341848927248059931676627686663106738695153743281845697833425156088913228540588407554149261 : Int) * 3421042561655731925751601 * 22600489916258480726425871376125478811164219497233200870361163186241069294437609212730801371890456165 := rfl
  have hBridge23 : ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH1) = N3.frac (313331475037618490007741779686712341848927248059931676627686663106738695153743281845697833425156088913228540588407554149261) (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 + (313331475037618490007741779686712341848927248059931676627686663106738695153743281845697833425156088913228540588407554149261 : Int) * 1) * (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) = (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316 : Int) * 1 * 25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH1)) = N3.frac (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316) (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316 : Int) * 25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 = (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316 : Int) * 25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F01LogY ^ 2) * q11EdgeS004G039082F01LogH1)) = q11EdgeS004G039082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 0 5 q11EdgeS004G039082F01LogH1 q11EdgeS004G039082F01LogH0 q11EdgeS004G039082F01LogH1_exact hBridge32
theorem q11EdgeS004G039082F01LogP0_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F01LogP0 := by
  have hBridge1 : q11EdgeS004G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082F01LogP1_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F01LogP1 := by
  have hBridge1 : q11EdgeS004G039082F01LogP1 = N3.frac (122092379481830234462001) (3421042561655731925751601) := rfl
  have hBridge2 : q11EdgeS004G039082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt4 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge8 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge10 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122092379481830234462001 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1 * 3421042561655731925751601 := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogP0 * (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122092379481830234462001 : Int) * 3421042561655731925751601 = (122092379481830234462001 : Int) * 3421042561655731925751601 := rfl
  have hBridge19 : (q11EdgeS004G039082F01LogP0 * (q11EdgeS004G039082F01LogY ^ 2)) = q11EdgeS004G039082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 0 q11EdgeS004G039082F01LogP0 q11EdgeS004G039082F01LogP1 q11EdgeS004G039082F01LogP0_exact hBridge19
theorem q11EdgeS004G039082F01LogP2_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F01LogP2 := by
  have hBridge1 : q11EdgeS004G039082F01LogP2 = N3.frac (14906549127535240431347349222464856089912924001) (11703532208660012374635422228230225166688754063201) := rfl
  have hBridge2 : q11EdgeS004G039082F01LogP1 = N3.frac (122092379481830234462001) (3421042561655731925751601) := rfl
  have hBridge3 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt4 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge8 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge10 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge9.trans hBridge8
  have hInt11 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11703532208660012374635422228230225166688754063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122092379481830234462001 : Int) * (122092379481830234462001 : Int) * (11703532208660012374635422228230225166688754063201 : Int) = (14906549127535240431347349222464856089912924001 : Int) * 3421042561655731925751601 * 3421042561655731925751601 := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogP1 * (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (14906549127535240431347349222464856089912924001) (11703532208660012374635422228230225166688754063201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11703532208660012374635422228230225166688754063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11703532208660012374635422228230225166688754063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14906549127535240431347349222464856089912924001 : Int) * 11703532208660012374635422228230225166688754063201 = (14906549127535240431347349222464856089912924001 : Int) * 11703532208660012374635422228230225166688754063201 := rfl
  have hBridge19 : (q11EdgeS004G039082F01LogP1 * (q11EdgeS004G039082F01LogY ^ 2)) = q11EdgeS004G039082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 1 q11EdgeS004G039082F01LogP1 q11EdgeS004G039082F01LogP2 q11EdgeS004G039082F01LogP1_exact hBridge19
theorem q11EdgeS004G039082F01LogP3_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F01LogP3 := by
  have hBridge1 : q11EdgeS004G039082F01LogP3 = N3.frac (1819976052843577971739825385667297349572973148835343568421907035386001) (40038281807534614825694974397485636553549099964168632940983797634580934801) := rfl
  have hBridge2 : q11EdgeS004G039082F01LogP2 = N3.frac (14906549127535240431347349222464856089912924001) (11703532208660012374635422228230225166688754063201) := rfl
  have hBridge3 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt4 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge8 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge10 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge9.trans hBridge8
  have hInt11 : (11703532208660012374635422228230225166688754063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40038281807534614825694974397485636553549099964168632940983797634580934801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14906549127535240431347349222464856089912924001 : Int) * (122092379481830234462001 : Int) * (40038281807534614825694974397485636553549099964168632940983797634580934801 : Int) = (1819976052843577971739825385667297349572973148835343568421907035386001 : Int) * 11703532208660012374635422228230225166688754063201 * 3421042561655731925751601 := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogP2 * (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (1819976052843577971739825385667297349572973148835343568421907035386001) (40038281807534614825694974397485636553549099964168632940983797634580934801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40038281807534614825694974397485636553549099964168632940983797634580934801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40038281807534614825694974397485636553549099964168632940983797634580934801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1819976052843577971739825385667297349572973148835343568421907035386001 : Int) * 40038281807534614825694974397485636553549099964168632940983797634580934801 = (1819976052843577971739825385667297349572973148835343568421907035386001 : Int) * 40038281807534614825694974397485636553549099964168632940983797634580934801 := rfl
  have hBridge19 : (q11EdgeS004G039082F01LogP2 * (q11EdgeS004G039082F01LogY ^ 2)) = q11EdgeS004G039082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 2 q11EdgeS004G039082F01LogP2 q11EdgeS004G039082F01LogP3 q11EdgeS004G039082F01LogP2_exact hBridge19
theorem q11EdgeS004G039082F01LogP4_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F01LogP4 := by
  have hBridge1 : q11EdgeS004G039082F01LogP4 = N3.frac (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001) (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401) := rfl
  have hBridge2 : q11EdgeS004G039082F01LogP3 = N3.frac (1819976052843577971739825385667297349572973148835343568421907035386001) (40038281807534614825694974397485636553549099964168632940983797634580934801) := rfl
  have hBridge3 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt4 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge8 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge10 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge9.trans hBridge8
  have hInt11 : (40038281807534614825694974397485636553549099964168632940983797634580934801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1819976052843577971739825385667297349572973148835343568421907035386001 : Int) * (122092379481830234462001 : Int) * (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 : Int) = (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001 : Int) * 40038281807534614825694974397485636553549099964168632940983797634580934801 * 3421042561655731925751601 := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogP3 * (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001) (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001 : Int) * 136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 = (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001 : Int) * 136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 := rfl
  have hBridge19 : (q11EdgeS004G039082F01LogP3 * (q11EdgeS004G039082F01LogY ^ 2)) = q11EdgeS004G039082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 3 q11EdgeS004G039082F01LogP3 q11EdgeS004G039082F01LogP4 q11EdgeS004G039082F01LogP3_exact hBridge19
theorem q11EdgeS004G039082F01LogP5_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F01LogP5 := by
  have hBridge1 : q11EdgeS004G039082F01LogP5 = N3.frac (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001) (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001) := rfl
  have hBridge2 : q11EdgeS004G039082F01LogP4 = N3.frac (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001) (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401) := rfl
  have hBridge3 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt4 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge8 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge10 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge9.trans hBridge8
  have hInt11 : (136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222205206891621637698558346291144155126744121940430670730093492445314086927151614409601848001 : Int) * (122092379481830234462001 : Int) * (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 : Int) = (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001 : Int) * 136972666159142307432884068946215023097964966649898187093097958704491329057197631592307887102366401 * 3421042561655731925751601 := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogP4 * (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001) (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001 : Int) * 468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 = (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001 : Int) * 468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 := rfl
  have hBridge19 : (q11EdgeS004G039082F01LogP4 * (q11EdgeS004G039082F01LogY ^ 2)) = q11EdgeS004G039082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 4 q11EdgeS004G039082F01LogP4 q11EdgeS004G039082F01LogP5 q11EdgeS004G039082F01LogP4_exact hBridge19
theorem q11EdgeS004G039082F01LogP6_exact : (q11EdgeS004G039082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F01LogP6 := by
  have hBridge1 : q11EdgeS004G039082F01LogP6 = N3.frac (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001) (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601) := rfl
  have hBridge2 : q11EdgeS004G039082F01LogP5 = N3.frac (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001) (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001) := rfl
  have hBridge3 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hInt4 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge8 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge10 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge9.trans hBridge8
  have hInt11 : (468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27129562442650467849760567489887294225855911309279587619395936604325732889925582607792326864125687657004725612310001 : Int) * (122092379481830234462001 : Int) * (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 : Int) = (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001 : Int) * 468589320713887583139508585303644410116533621060239473101581092245882664552355225274422507473362084742120553437077614358001 * 3421042561655731925751601 := rfl
  have hBridge15 : (q11EdgeS004G039082F01LogP5 * (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001) (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001 : Int) * 1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 = (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001 : Int) * 1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 := rfl
  have hBridge19 : (q11EdgeS004G039082F01LogP5 * (q11EdgeS004G039082F01LogY ^ 2)) = q11EdgeS004G039082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01LogY ^ 2) 5 q11EdgeS004G039082F01LogP5 q11EdgeS004G039082F01LogP6 q11EdgeS004G039082F01LogP5_exact hBridge19
def q11EdgeS004G039082F01LogPositive : QI := ⟨((2628015791647 : Rat) / 1099511627776), ((1314007896715 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082F01LogPositive_exact : logPos q11EdgeS004G039082F01LogArgument q11EdgeS004G039082F01LogK = q11EdgeS004G039082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082F01LogArgument q11EdgeS004G039082F01LogK q11EdgeS004G039082F01LogDown q11EdgeS004G039082F01LogUp q11EdgeS004G039082F01LogY q11EdgeS004G039082F01LogH0 q11EdgeS004G039082F01LogP6 q11EdgeS004G039082F01LogPositive
    q11EdgeS004G039082F01LogDown_exact q11EdgeS004G039082F01LogUp_exact q11EdgeS004G039082F01LogY_exact q11EdgeS004G039082F01LogH0_exact q11EdgeS004G039082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F01LogDown = N3.frac (750094428025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082F01LogUp = N3.frac (375047214013) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G039082F01LogY = N3.frac (-349417199751) (1849606055801) := rfl
  have hBridge7 : q11EdgeS004G039082F01LogH0 = N3.frac (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316) (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055) := rfl
  have hBridge8 : q11EdgeS004G039082F01LogP6 = N3.frac (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001) (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750094428025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750094428024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849606055801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849606055800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349417199751 : Int) * 1 < (0 : Int) * 1849606055801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349417199750 rfl
  have hBridge16 : q11EdgeS004G039082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082F01LogY) = N3.frac (349417199751) (1849606055801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349417199751) (1849606055801))
  have hInt18 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349417199751 : Int) * (26085744114301435562680713971387154898258276406373102697214646736630285245533280671938935744460070749729858979627676343839316 : Int) * (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) = (-9114807661840337285831262114775482001640290249074640874586287090096044668274610413065234611496358432801950464373624824643279637019210316 : Int) * 1849606055801 * 25772412639263817072672972191700442556409349158313171020586960073523546550379537390093237911034914660816630439039268789690055 := rfl
  have hBridge22 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0) = N3.frac (-9114807661840337285831262114775482001640290249074640874586287090096044668274610413065234611496358432801950464373624824643279637019210316) (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9114807661840337285831262114775482001640290249074640874586287090096044668274610413065234611496358432801950464373624824643279637019210316 : Int) * (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) = (-18229615323680674571662524229550964003280580498149281749172574180192089336549220826130469222992716865603900928747249649286559274038420632 : Int) * 1 * 47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) = N3.frac (-18229615323680674571662524229550964003280580498149281749172574180192089336549220826130469222992716865603900928747249649286559274038420632) (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2965036900916776613181746318972271368213502818292782641087103594597815610436665554990334336809920104815706151567201349248586552367929779905182410916898574645401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349417199751 : Int) * (3312312832924090117834053747556968068590131074329372044664083397830836251909534911255821756164131127783472056987590211691340299983066772001 : Int) * (2965036900916776613181746318972271368213502818292782641087103594597815610436665554990334336809920104815706151567201349248586552367929779905182410916898574645401 : Int) = (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * 1849606055801 * 1603064010099557303348036952112212764988823738218533690285771749746414210830309901918685114475932729426798959790567609520688932401801606911012909601 := rfl
  have hBridge32 : ((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) = N3.frac (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751) (2965036900916776613181746318972271368213502818292782641087103594597815610436665554990334336809920104815706151567201349248586552367929779905182410916898574645401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849606055801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349417199751 : Int) * (-349417199751 : Int) * (3421042561655731925751601 : Int) = (122092379481830234462001 : Int) * 1849606055801 * 1849606055801 := rfl
  have hBridge37 : (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) = N3.frac (122092379481830234462001) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082F01LogY ^ 2) = (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogY) := pow_two q11EdgeS004G039082F01LogY
  have hBridge39 : (q11EdgeS004G039082F01LogY ^ 2) = N3.frac (122092379481830234462001) (3421042561655731925751601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3421042561655731925751601 - (122092379481830234462001 : Int) * 1) * (3421042561655731925751601 : Int) = (3298950182173901691289600 : Int) * 1 * 3421042561655731925751601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2)) = N3.frac (3298950182173901691289600) (3421042561655731925751601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2965036900916776613181746318972271368213502818292782641087103594597815610436665554990334336809920104815706151567201349248586552367929779905182410916898574645401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3421042561655731925751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2859218746374684489641290056784060231977864268109092914655225116067653462522610821441552915483154849728166919873128287720612819765516027228646623258554767769600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3298950182173901691289600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * 3421042561655731925751601 * (2859218746374684489641290056784060231977864268109092914655225116067653462522610821441552915483154849728166919873128287720612819765516027228646623258554767769600 : Int) = (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * 2965036900916776613181746318972271368213502818292782641087103594597815610436665554990334336809920104815706151567201349248586552367929779905182410916898574645401 * (3298950182173901691289600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))) = N3.frac (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751) (2859218746374684489641290056784060231977864268109092914655225116067653462522610821441552915483154849728166919873128287720612819765516027228646623258554767769600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2859218746374684489641290056784060231977864268109092914655225116067653462522610821441552915483154849728166919873128287720612819765516027228646623258554767769600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * (1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 : Int) = (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * 1 * 2859218746374684489641290056784060231977864268109092914655225116067653462522610821441552915483154849728166919873128287720612819765516027228646623258554767769600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2)))) = N3.frac (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751) (1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G039082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G039082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G039082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375047214013 : Int) * 1099511627776 - (750094428025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G039082F01LogUp - q11EdgeS004G039082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750094428025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750094428025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750094428025 : Int) = (1 : Int) * 1099511627776 * (750094428025 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082F01LogUp - q11EdgeS004G039082F01LogDown) / q11EdgeS004G039082F01LogDown) = N3.frac (1) (750094428025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18229615323680674571662524229550964003280580498149281749172574180192089336549220826130469222992716865603900928747249649286559274038420632 : Int) * 1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 - (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * 47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055) * (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) = (-6013859292032820945017585807297343491351892784535732020112600673068015986175784400084698115665456999608565233938031695190140089775352592586030179751847633391981 : Int) * 47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 * 1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) = N3.frac (-6013859292032820945017585807297343491351892784535732020112600673068015986175784400084698115665456999608565233938031695190140089775352592586030179751847633391981) (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6013859292032820945017585807297343491351892784535732020112600673068015986175784400084698115665456999608565233938031695190140089775352592586030179751847633391981 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800) * (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 : Int) = (716916042067523287225649099130238474829125885706063941883864070636526946172330340134628612125887358679400491222754115833619106975318518506842297795087842870441222669558782983 : Int) * 15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogK : Rat) * L2.lo)) = N3.frac (716916042067523287225649099130238474829125885706063941883864070636526946172330340134628612125887358679400491222754115833619106975318518506842297795087842870441222669558782983) (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18229615323680674571662524229550964003280580498149281749172574180192089336549220826130469222992716865603900928747249649286559274038420632 : Int) * 1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 + (1157379074779637486123146685780183239874486498546218420096785322315180110740846115267783528835253821818074361612759664326685429156099504189844190971751 : Int) * 47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055) * (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) = (-6013859266570481299865561112588116404187861507297029052095795430938738895241821963786083579774219365232981153940395739709427474588273151151841087575275432013459 : Int) * 47668810490184589324078621875826810024066465749509083381737020993522551903548715691669359304270413039793677548058460917853701601824759055 * 1429609373187342244820645028392030115988932134054546457327612558033826731261305410720776457741577424864083459936564143860306409882758013614323311629277383884800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) = N3.frac (-6013859266570481299865561112588116404187861507297029052095795430938738895241821963786083579774219365232981153940395739709427474588273151151841087575275432013459) (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750094428025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6013859266570481299865561112588116404187861507297029052095795430938738895241821963786083579774219365232981153940395739709427474588273151151841087575275432013459 : Int) * 750094428025 + (1 : Int) * 15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800) * (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) = (-6013859266549516335299077703676745301335824251922859918699372197281958342144642337467829061477794720844412604856611978643803865455393710164461359799090613808787 : Int) * 15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 * 750094428025 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogUp - q11EdgeS004G039082F01LogDown) / q11EdgeS004G039082F01LogDown)) = N3.frac (-6013859266549516335299077703676745301335824251922859918699372197281958342144642337467829061477794720844412604856611978643803865455393710164461359799090613808787) (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6013859266549516335299077703676745301335824251922859918699372197281958342144642337467829061477794720844412604856611978643803865455393710164461359799090613808787 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800) * (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 : Int) = (716916042553578749295759628382116092642010729796756870703839761281448395607632254639068107791688592292145142887908556203041178366560883480891337673696515435562381759823832057 : Int) * 15725703105060764693027095312312331275878253474600011030603738138372094043874359517928541035157351673504918059302205582463370508710338149757556427922051222732800 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogUp - q11EdgeS004G039082F01LogDown) / q11EdgeS004G039082F01LogDown)) + ((q11EdgeS004G039082F01LogK : Rat) * L2.hi)) = N3.frac (716916042553578749295759628382116092642010729796756870703839761281448395607632254639068107791688592292145142887908556203041178366560883480891337673696515435562381759823832057) (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2628015791647 : Int) * 299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 ≤ (716916042067523287225649099130238474829125885706063941883864070636526946172330340134628612125887358679400491222754115833619106975318518506842297795087842870441222669558782983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224608709420075271411838570618906552906965594882374842892688223881475229034178348222778993371384539412462154690632253399985319890602032174095681935140980738249641355858935808 rfl
  have hInt115 : (716916042067523287225649099130238474829125885706063941883864070636526946172330340134628612125887358679400491222754115833619106975318518506842297795087842870441222669558782983 : Int) * 1099511627776 < ((2628015791647 : Int)+1) * 299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75335273754454084457971444340663974663344110367411744452506366465282546155685991947671999883417242690216488713416772754787829765890928751150679376238475261750358644141064191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogK : Rat) * L2.lo))) = N3.frac (2628015791647) 1099511627776 := root129_rdn_cert (2628015791647 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2628015793430 : Int)-1) * 299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 < (716916042553578749295759628382116092642010729796756870703839761281448395607632254639068107791688592292145142887908556203041178366560883480891337673696515435562381759823832057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148062982531817765379214978450454335212827578387050679503326322225203855481378422488720278132326003831187237692856137360806295568693497964038839243909382735433063990120415231 rfl
  have hInt119 : (716916042553578749295759628382116092642010729796756870703839761281448395607632254639068107791688592292145142887908556203041178366560883480891337673696515435562381759823832057 : Int) * 1099511627776 ≤ (2628015793430 : Int) * 299943983174529355869810014959570527570309705249786587345194590346757775189864340170450993254801782102678643404049026154773149656492960925246361311379456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151881000642711590490595036509116192357482126862735907841868268121553919708485917681730715122475778271491405711192888793966854087799462961207522067470073264566936009879584768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogUp - q11EdgeS004G039082F01LogDown) / q11EdgeS004G039082F01LogDown)) + ((q11EdgeS004G039082F01LogK : Rat) * L2.hi))) = N3.frac (2628015793430) 1099511627776 := root129_rup_cert (2628015793430 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082F01LogPositive.lo = N3.frac (2628015791647) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082F01LogPositive.hi = N3.frac (1314007896715) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2628015791647 : Int) * 1099511627776 = (2628015791647 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogK : Rat) * L2.lo))) = q11EdgeS004G039082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2628015793430 : Int) * 549755813888 = (1314007896715 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082F01LogY * q11EdgeS004G039082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082F01LogY) * q11EdgeS004G039082F01LogP6) / ((1 : Rat) - (q11EdgeS004G039082F01LogY ^ 2))))) + ((q11EdgeS004G039082F01LogUp - q11EdgeS004G039082F01LogDown) / q11EdgeS004G039082F01LogDown)) + ((q11EdgeS004G039082F01LogK : Rat) * L2.hi))) = q11EdgeS004G039082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082F01LogValue : QI := ⟨((2628015791647 : Rat) / 1099511627776), ((1314007896715 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082F01LogValue_exact : logI q11EdgeS004G039082F01LogArgument = q11EdgeS004G039082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082F01LogArgument q11EdgeS004G039082F01LogK q11EdgeS004G039082F01LogPositive q11EdgeS004G039082F01LogValue q11EdgeS004G039082F01LogK_exact q11EdgeS004G039082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F01LogArgument = N3.frac (561714335553982796011533481094111712809263721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (561714335553982796011533481094111712809263721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561714335553982796011533481094111712809263720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F01LogPositive.lo = N3.frac (2628015791647) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082F01LogPositive.hi = N3.frac (1314007896715) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G039082F01LogValue.lo = N3.frac (2628015791647) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082F01LogValue.hi = N3.frac (1314007896715) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2628015791647 : Int) * 1099511627776 = (2628015791647 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082F01LogPositive.lo = q11EdgeS004G039082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1314007896715 : Int) * 549755813888 = (1314007896715 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G039082F01LogPositive.hi = q11EdgeS004G039082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082F01AtanMagnitude : Rat := ((22465982119908064830061 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082F01AtanReduced : Rat := ((7549435935350000000000 : Rat) / 22465982119908064830061)
def q11EdgeS004G039082F01AtanRatio : Rat := ((7731761621491935169939 : Rat) / 97413364414982259320244)
def q11EdgeS004G039082F01AtanDown : Rat := ((21817236929 : Rat) / 274877906944)
def q11EdgeS004G039082F01AtanUp : Rat := ((87268947717 : Rat) / 1099511627776)
def q11EdgeS004G039082F01AtanIndex : Nat := 1
theorem q11EdgeS004G039082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082F01AtanArgument = q11EdgeS004G039082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082F01AtanArgument = N3.frac (22465982119908064830061) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (22465982119908064830061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22465982119908064830061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082F01AtanMagnitude = N3.frac (22465982119908064830061) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22465982119908064830061 : Int) * 7549435935350000000000 = (22465982119908064830061 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082F01AtanArgument = q11EdgeS004G039082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082F01AtanMagnitude = q11EdgeS004G039082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G039082F01AtanMagnitude = N3.frac (22465982119908064830061) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (22465982119908064830061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14916546184558064830060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (22465982119908064830061 : Int) = (7549435935350000000000 : Int) * 1 * (22465982119908064830061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082F01AtanMagnitude) = N3.frac (7549435935350000000000) (22465982119908064830061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082F01AtanReduced = N3.frac (7549435935350000000000) (22465982119908064830061) := rfl
  have hInt14 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 22465982119908064830061 = (7549435935350000000000 : Int) * 22465982119908064830061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082F01AtanMagnitude) = q11EdgeS004G039082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082F01AtanIndex_exact : atIdx q11EdgeS004G039082F01AtanReduced = q11EdgeS004G039082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G039082F01AtanReduced = N3.frac (7549435935350000000000) (22465982119908064830061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (22465982119908064830061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22465982119908064830060 rfl
  have hInt12 : (1 : Int) * 22465982119908064830061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37929505362891935169939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22465982119908064830061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22465982119908064830060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7549435935350000000000 : Int) * 8 < (3 : Int) * 22465982119908064830061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7002458876924194490182 rfl
  have hBridge25 : q11EdgeS004G039082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G039082F01AtanIndex]
theorem q11EdgeS004G039082F01AtanRatio_exact : (q11EdgeS004G039082F01AtanReduced - (q11EdgeS004G039082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082F01AtanReduced * ((q11EdgeS004G039082F01AtanIndex : Rat) / 4)) = q11EdgeS004G039082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G039082F01AtanReduced = N3.frac (7549435935350000000000) (22465982119908064830061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G039082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G039082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89863928479632259320244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (1 : Int) * 22465982119908064830061) * (89863928479632259320244 : Int) = (7731761621491935169939 : Int) * 22465982119908064830061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082F01AtanReduced - ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7731761621491935169939) (89863928479632259320244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (1 : Int) * (22465982119908064830061 : Int) = (1887358983837500000000 : Int) * 22465982119908064830061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082F01AtanReduced * ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1887358983837500000000) (22465982119908064830061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 22465982119908064830061 + (1887358983837500000000 : Int) * 1) * (22465982119908064830061 : Int) = (24353341103745564830061 : Int) * 1 * 22465982119908064830061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082F01AtanReduced * ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24353341103745564830061) (22465982119908064830061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89863928479632259320244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22465982119908064830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97413364414982259320244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24353341103745564830061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7731761621491935169939 : Int) * 22465982119908064830061 * (97413364414982259320244 : Int) = (7731761621491935169939 : Int) * 89863928479632259320244 * (24353341103745564830061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F01AtanReduced - ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F01AtanReduced * ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7731761621491935169939) (97413364414982259320244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082F01AtanRatio = N3.frac (7731761621491935169939) (97413364414982259320244) := rfl
  have hInt35 : (97413364414982259320244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (97413364414982259320244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7731761621491935169939 : Int) * 97413364414982259320244 = (7731761621491935169939 : Int) * 97413364414982259320244 := rfl
  have hBridge38 : ((q11EdgeS004G039082F01AtanReduced - ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F01AtanReduced * ((q11EdgeS004G039082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082F01AtanDown_exact : rdn q11EdgeS004G039082F01AtanRatio = q11EdgeS004G039082F01AtanDown := by
  have hBridge1 : q11EdgeS004G039082F01AtanRatio = N3.frac (7731761621491935169939) (97413364414982259320244) := rfl
  have hInt2 : 0 < (97413364414982259320244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87268947716 : Int) * 97413364414982259320244 ≤ (7731761621491935169939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51861108669965736262960 rfl
  have hInt4 : (7731761621491935169939 : Int) * 1099511627776 < ((87268947716 : Int)+1) * 97413364414982259320244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45552255745016523057283 rfl
  have hBridge5 : (rdn q11EdgeS004G039082F01AtanRatio) = N3.frac (87268947716) 1099511627776 := root129_rdn_cert (87268947716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87268947716 : Int) * 274877906944 = (21817236929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082F01AtanRatio) = q11EdgeS004G039082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082F01AtanUp_exact : rup q11EdgeS004G039082F01AtanRatio = q11EdgeS004G039082F01AtanUp := by
  have hBridge1 : q11EdgeS004G039082F01AtanRatio = N3.frac (7731761621491935169939) (97413364414982259320244) := rfl
  have hInt2 : 0 < (97413364414982259320244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87268947717 : Int)-1) * 97413364414982259320244 < (7731761621491935169939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51861108669965736262959 rfl
  have hInt4 : (7731761621491935169939 : Int) * 1099511627776 ≤ (87268947717 : Int) * 97413364414982259320244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45552255745016523057284 rfl
  have hBridge5 : (rup q11EdgeS004G039082F01AtanRatio) = N3.frac (87268947717) 1099511627776 := root129_rup_cert (87268947717 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F01AtanUp = N3.frac (87268947717) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87268947717 : Int) * 1099511627776 = (87268947717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082F01AtanRatio) = q11EdgeS004G039082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082F01AtanH0 : Rat := ((8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G039082F01AtanH1 : Rat := ((37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G039082F01AtanH2 : Rat := ((297593316183875214033170143262779650867131044411358334534399255762897733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G039082F01AtanH3 : Rat := ((562435060837004196709922981805457189987995150655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G039082F01AtanH4 : Rat := ((826852574540112465451127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G039082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F01AtanP1 : Rat := ((475991827216121351041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G039082F01AtanP2 : Rat := ((226568219576541922518136322189787151783681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G039082F01AtanP3 : Rat := ((107844620825341585759336333839572589895712294830899470696161921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G039082F01AtanP4 : Rat := ((51333158122084114459940871856409216312510069761175261561887588904725970179817909761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G039082F01AtanP5 : Rat := ((24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G039082F01AtanP6 : Rat := ((11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G039082F01AtanH6_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 6 0 = q11EdgeS004G039082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082F01AtanH5_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 5 1 = q11EdgeS004G039082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-475991827216121351041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH6)) = q11EdgeS004G039082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F01AtanDown ^ 2) 5 0 q11EdgeS004G039082F01AtanH6 q11EdgeS004G039082F01AtanH5 q11EdgeS004G039082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b74932d55d28ec63 : q11EdgeS004G039082F01AtanH4 = N3.frac (826852574540112465451127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanH4_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 4 2 = q11EdgeS004G039082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH4 = N3.frac (826852574540112465451127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b74932d55d28ec63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-475991827216121351041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-475991827216121351041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH5) = N3.frac (-475991827216121351041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-475991827216121351041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826852574540112465451127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH5)) = N3.frac (826852574540112465451127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826852574540112465451127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826852574540112465451127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH5)) = q11EdgeS004G039082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F01AtanDown ^ 2) 4 1 q11EdgeS004G039082F01AtanH5 q11EdgeS004G039082F01AtanH4 q11EdgeS004G039082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0cb9631fed700c7f : q11EdgeS004G039082F01AtanH3 = N3.frac (562435060837004196709922981805457189987995150655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanH3_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 3 3 = q11EdgeS004G039082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH3 = N3.frac (562435060837004196709922981805457189987995150655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0cb9631fed700c7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F01AtanH4 = N3.frac (826852574540112465451127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b74932d55d28ec63
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-475991827216121351041 : Int) * (826852574540112465451127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-393575067793702312736894585220412002796073207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH4) = N3.frac (-393575067793702312736894585220412002796073207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-393575067793702312736894585220412002796073207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562435060837004196709922981805457189987995150655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH4)) = N3.frac (562435060837004196709922981805457189987995150655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562435060837004196709922981805457189987995150655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562435060837004196709922981805457189987995150655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH4)) = q11EdgeS004G039082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F01AtanDown ^ 2) 3 2 q11EdgeS004G039082F01AtanH4 q11EdgeS004G039082F01AtanH3 q11EdgeS004G039082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f3d1edf1a4d13e4 : q11EdgeS004G039082F01AtanH2 = N3.frac (297593316183875214033170143262779650867131044411358334534399255762897733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanH2_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 2 4 = q11EdgeS004G039082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH2 = N3.frac (297593316183875214033170143262779650867131044411358334534399255762897733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2f3d1edf1a4d13e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F01AtanH3 = N3.frac (562435060837004196709922981805457189987995150655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0cb9631fed700c7f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-475991827216121351041 : Int) * (562435060837004196709922981805457189987995150655 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-267714492298216002019544004418802808431522589154306627215514936081855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH3) = N3.frac (-267714492298216002019544004418802808431522589154306627215514936081855) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-267714492298216002019544004418802808431522589154306627215514936081855 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297593316183875214033170143262779650867131044411358334534399255762897733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH3)) = N3.frac (297593316183875214033170143262779650867131044411358334534399255762897733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297593316183875214033170143262779650867131044411358334534399255762897733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297593316183875214033170143262779650867131044411358334534399255762897733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH3)) = q11EdgeS004G039082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F01AtanDown ^ 2) 2 3 q11EdgeS004G039082F01AtanH3 q11EdgeS004G039082F01AtanH2 q11EdgeS004G039082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8abfa6f4f541ce7 : q11EdgeS004G039082F01AtanH1 = N3.frac (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanH1_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 1 5 = q11EdgeS004G039082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH1 = N3.frac (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a8abfa6f4f541ce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F01AtanH2 = N3.frac (297593316183875214033170143262779650867131044411358334534399255762897733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2f3d1edf1a4d13e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-475991827216121351041 : Int) * (297593316183875214033170143262779650867131044411358334534399255762897733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-141651986337667700622095296729304001064843302112267241704482031923571985589610554217076090053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH2) = N3.frac (-141651986337667700622095296729304001064843302112267241704482031923571985589610554217076090053) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-141651986337667700622095296729304001064843302112267241704482031923571985589610554217076090053 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH2)) = N3.frac (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH2)) = q11EdgeS004G039082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F01AtanDown ^ 2) 1 4 q11EdgeS004G039082F01AtanH2 q11EdgeS004G039082F01AtanH1 q11EdgeS004G039082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_408ca265782cdf17 : q11EdgeS004G039082F01AtanH0 = N3.frac (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanH0_exact : hsum (-q11EdgeS004G039082F01AtanDown ^ 2) 0 6 = q11EdgeS004G039082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge8 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (-475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F01AtanH0 = N3.frac (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_408ca265782cdf17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F01AtanH1 = N3.frac (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a8abfa6f4f541ce7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-475991827216121351041 : Int) * (37502772856323635173618781025076004415166292612834234670051393472145394434036851776052107418427 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17851013377552645547064672395701739711666031103515391238913377695771109924397582708081123418719963020614701939032507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH1) = N3.frac (-17851013377552645547064672395701739711666031103515391238913377695771109924397582708081123418719963020614701939032507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17851013377552645547064672395701739711666031103515391238913377695771109924397582708081123418719963020614701939032507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH1)) = N3.frac (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F01AtanDown ^ 2)) * q11EdgeS004G039082F01AtanH1)) = q11EdgeS004G039082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F01AtanDown ^ 2) 0 5 q11EdgeS004G039082F01AtanH1 q11EdgeS004G039082F01AtanH0 q11EdgeS004G039082F01AtanH1_exact hBridge33
theorem q11EdgeS004G039082F01AtanP0_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a9bca05e3e5b097 : q11EdgeS004G039082F01AtanP1 = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanP1_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP1 = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2a9bca05e3e5b097
  have hBridge2 : q11EdgeS004G039082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge10 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (475991827216121351041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01AtanP0 * (q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475991827216121351041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (475991827216121351041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F01AtanP0 * (q11EdgeS004G039082F01AtanDown ^ 2)) = q11EdgeS004G039082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01AtanDown ^ 2) 0 q11EdgeS004G039082F01AtanP0 q11EdgeS004G039082F01AtanP1 q11EdgeS004G039082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f10d2950abf5522 : q11EdgeS004G039082F01AtanP2 = N3.frac (226568219576541922518136322189787151783681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanP2_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP2 = N3.frac (226568219576541922518136322189787151783681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5f10d2950abf5522
  have hBridge2 : q11EdgeS004G039082F01AtanP1 = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2a9bca05e3e5b097
  have hBridge3 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge10 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475991827216121351041 : Int) * (475991827216121351041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (226568219576541922518136322189787151783681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01AtanP1 * (q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (226568219576541922518136322189787151783681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226568219576541922518136322189787151783681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (226568219576541922518136322189787151783681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F01AtanP1 * (q11EdgeS004G039082F01AtanDown ^ 2)) = q11EdgeS004G039082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01AtanDown ^ 2) 1 q11EdgeS004G039082F01AtanP1 q11EdgeS004G039082F01AtanP2 q11EdgeS004G039082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9362822cf3660133 : q11EdgeS004G039082F01AtanP3 = N3.frac (107844620825341585759336333839572589895712294830899470696161921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanP3_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP3 = N3.frac (107844620825341585759336333839572589895712294830899470696161921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9362822cf3660133
  have hBridge2 : q11EdgeS004G039082F01AtanP2 = N3.frac (226568219576541922518136322189787151783681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5f10d2950abf5522
  have hBridge3 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge10 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226568219576541922518136322189787151783681 : Int) * (475991827216121351041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (107844620825341585759336333839572589895712294830899470696161921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01AtanP2 * (q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (107844620825341585759336333839572589895712294830899470696161921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107844620825341585759336333839572589895712294830899470696161921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (107844620825341585759336333839572589895712294830899470696161921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F01AtanP2 * (q11EdgeS004G039082F01AtanDown ^ 2)) = q11EdgeS004G039082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01AtanDown ^ 2) 2 q11EdgeS004G039082F01AtanP2 q11EdgeS004G039082F01AtanP3 q11EdgeS004G039082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95d91a700bc314cc : q11EdgeS004G039082F01AtanP4 = N3.frac (51333158122084114459940871856409216312510069761175261561887588904725970179817909761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanP4_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP4 = N3.frac (51333158122084114459940871856409216312510069761175261561887588904725970179817909761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95d91a700bc314cc
  have hBridge2 : q11EdgeS004G039082F01AtanP3 = N3.frac (107844620825341585759336333839572589895712294830899470696161921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9362822cf3660133
  have hBridge3 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge10 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107844620825341585759336333839572589895712294830899470696161921 : Int) * (475991827216121351041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (51333158122084114459940871856409216312510069761175261561887588904725970179817909761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01AtanP3 * (q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (51333158122084114459940871856409216312510069761175261561887588904725970179817909761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51333158122084114459940871856409216312510069761175261561887588904725970179817909761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (51333158122084114459940871856409216312510069761175261561887588904725970179817909761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F01AtanP3 * (q11EdgeS004G039082F01AtanDown ^ 2)) = q11EdgeS004G039082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01AtanDown ^ 2) 3 q11EdgeS004G039082F01AtanP3 q11EdgeS004G039082F01AtanP4 q11EdgeS004G039082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83761d038e04b1e9 : q11EdgeS004G039082F01AtanP5 = N3.frac (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanP5_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP5 = N3.frac (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_83761d038e04b1e9
  have hBridge2 : q11EdgeS004G039082F01AtanP4 = N3.frac (51333158122084114459940871856409216312510069761175261561887588904725970179817909761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95d91a700bc314cc
  have hBridge3 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge10 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51333158122084114459940871856409216312510069761175261561887588904725970179817909761 : Int) * (475991827216121351041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01AtanP4 * (q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F01AtanP4 * (q11EdgeS004G039082F01AtanDown ^ 2)) = q11EdgeS004G039082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01AtanDown ^ 2) 4 q11EdgeS004G039082F01AtanP4 q11EdgeS004G039082F01AtanP5 q11EdgeS004G039082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68ccb7aa42b09980 : q11EdgeS004G039082F01AtanP6 = N3.frac (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanP6_exact : (q11EdgeS004G039082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G039082F01AtanP6 = N3.frac (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_68ccb7aa42b09980
  have hBridge2 : q11EdgeS004G039082F01AtanP5 = N3.frac (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_83761d038e04b1e9
  have hBridge3 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21817236929 : Int) * (21817236929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (475991827216121351041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F01AtanDown ^ 2) = (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanDown) := pow_two q11EdgeS004G039082F01AtanDown
  have hBridge10 : (q11EdgeS004G039082F01AtanDown ^ 2) = N3.frac (475991827216121351041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24434163731304898176010475142631609830812484645942958764748104748127145028498423499601247715915941411201 : Int) * (475991827216121351041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F01AtanP5 * (q11EdgeS004G039082F01AtanDown ^ 2)) = N3.frac (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F01AtanP5 * (q11EdgeS004G039082F01AtanDown ^ 2)) = q11EdgeS004G039082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F01AtanDown ^ 2) 5 q11EdgeS004G039082F01AtanP5 q11EdgeS004G039082F01AtanP6 q11EdgeS004G039082F01AtanP5_exact hBridge19
def q11EdgeS004G039082F01AtanSeries : QI := ⟨((182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791 : Rat) / (45045 * 2 ^ 494)), ((182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G039082F01AtanShifted : QI := ⟨((71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G039082F01AtanPositive : QI := ⟨((273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G039082F01AtanValue : QI := ⟨((342666389067 : Rat) / 274877906944), ((685332778135 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ec8c24405c372511 : q11EdgeS004G039082F01AtanSeries.lo = N3.frac (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa3a112d546d43da : q11EdgeS004G039082F01AtanSeries.hi = N3.frac (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanSeries_exact : atser q11EdgeS004G039082F01AtanRatio = q11EdgeS004G039082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082F01AtanRatio q11EdgeS004G039082F01AtanDown q11EdgeS004G039082F01AtanUp q11EdgeS004G039082F01AtanH0 q11EdgeS004G039082F01AtanP6 q11EdgeS004G039082F01AtanSeries
    q11EdgeS004G039082F01AtanDown_exact q11EdgeS004G039082F01AtanUp_exact q11EdgeS004G039082F01AtanH0_exact q11EdgeS004G039082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F01AtanDown = N3.frac (21817236929) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G039082F01AtanUp = N3.frac (87268947717) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082F01AtanH0 = N3.frac (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_408ca265782cdf17
  have hBridge7 : q11EdgeS004G039082F01AtanP6 = N3.frac (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_68ccb7aa42b09980
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21817236929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21817236929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21817236929 : Int) * (8515145953529126758862114949291649624950915004656657902788638912661193011215467090326320912404794580441570672211787333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (185776956753160582200568612290728740588808102651935443762439984966958185829486799779051587270822858517068896796542360710622020357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanH0) = N3.frac (185776956753160582200568612290728740588808102651935443762439984966958185829486799779051587270822858517068896796542360710622020357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21817236929 : Int) * (11630462240961700054014809933979626054513486153819808692629374361506727472618357266200157406050810911875590870805160250410241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) = N3.frac (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) / (13 : Rat)) = N3.frac (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((185776956753160582200568612290728740588808102651935443762439984966958185829486799779051587270822858517068896796542360710622020357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanH0) - ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) / (13 : Rat))) = N3.frac (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((185776956753160582200568612290728740588808102651935443762439984966958185829486799779051587270822858517068896796542360710622020357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (253744550304849698893073206004536349490142197243647704620548796430030370697548060471457557664904599876968305800225610179013197344989889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (182479829763015896643083713681881909503878595282798133799143471078709342651845161642220766689636744618326950132648302298464867516916994760693678049535561 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanH0) + ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) / (13 : Rat))) = N3.frac (182479829763015896643083713681881909503878595282798133799143471078709342651845161642220766689636744618326950132648302298464867516916994760693678049535561) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((87268947717 : Int) * 274877906944 - (21817236929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G039082F01AtanUp - q11EdgeS004G039082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((182479829763015896643083713681881909503878595282798133799143471078709342651845161642220766689636744618326950132648302298464867516916994760693678049535561 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanH0) + ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F01AtanUp - q11EdgeS004G039082F01AtanDown)) = N3.frac (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082F01AtanSeries.lo = N3.frac (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec8c24405c372511
  have hBridge52 : q11EdgeS004G039082F01AtanSeries.hi = N3.frac (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa3a112d546d43da
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanH0) - ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) / (13 : Rat))) = q11EdgeS004G039082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanH0) + ((q11EdgeS004G039082F01AtanDown * q11EdgeS004G039082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F01AtanUp - q11EdgeS004G039082F01AtanDown)) = q11EdgeS004G039082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4adbe1d06c1d24c7 : q11EdgeS004G039082F01AtanShifted.lo = N3.frac (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_117245c3c2d64f90 : q11EdgeS004G039082F01AtanShifted.hi = N3.frac (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanShifted_exact : atanS q11EdgeS004G039082F01AtanReduced = q11EdgeS004G039082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082F01AtanReduced q11EdgeS004G039082F01AtanRatio q11EdgeS004G039082F01AtanIndex q11EdgeS004G039082F01AtanSeries q11EdgeS004G039082F01AtanShifted
    q11EdgeS004G039082F01AtanIndex_exact q11EdgeS004G039082F01AtanRatio_exact q11EdgeS004G039082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082F01AtanSeries.lo = N3.frac (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec8c24405c372511
  have hBridge9 : q11EdgeS004G039082F01AtanSeries.hi = N3.frac (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa3a112d546d43da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (182479829763014138193350101073468580506560983845896167113716572600116322248685901531751832681577677417452332343771154908105671953438454199236077269604791 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G039082F01AtanSeries.lo) = N3.frac (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (182479829765111285464581032874508744123162765794795559405041726568333645117259043033137119294835354274608644840532113356753140155958022993036778669024841 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G039082F01AtanSeries.hi) = N3.frac (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082F01AtanShifted.lo = N3.frac (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4adbe1d06c1d24c7
  have hBridge21 : q11EdgeS004G039082F01AtanShifted.hi = N3.frac (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_117245c3c2d64f90
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G039082F01AtanSeries.lo) = q11EdgeS004G039082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G039082F01AtanSeries.hi) = q11EdgeS004G039082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cc9ecc0346d1d556 : q11EdgeS004G039082F01AtanPositive.lo = N3.frac (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd03c857f6d5def6 : q11EdgeS004G039082F01AtanPositive.hi = N3.frac (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F01AtanPositive_exact : atanP q11EdgeS004G039082F01AtanMagnitude = q11EdgeS004G039082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082F01AtanMagnitude q11EdgeS004G039082F01AtanReduced q11EdgeS004G039082F01AtanShifted q11EdgeS004G039082F01AtanPositive
    q11EdgeS004G039082F01AtanReduced_exact q11EdgeS004G039082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F01AtanMagnitude = N3.frac (22465982119908064830061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (22465982119908064830061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14916546184558064830060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082F01AtanShifted.lo = N3.frac (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4adbe1d06c1d24c7
  have hBridge24 : q11EdgeS004G039082F01AtanShifted.hi = N3.frac (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_117245c3c2d64f90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (71228718115526619586058466671333676740490507446177868923104005060555765335033706388000781549983647674582867733490509920470608600635797760018862703280197892710875093497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F01AtanShifted.hi) = N3.frac (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (71228718115326620036589592641321882929568596587253540366047805843871173012813454268339749831481322185199769544836411936885070114491397685536205282339348685279537309191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F01AtanShifted.lo) = N3.frac (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082F01AtanPositive.lo = N3.frac (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc9ecc0346d1d556
  have hBridge46 : q11EdgeS004G039082F01AtanPositive.hi = N3.frac (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd03c857f6d5def6
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F01AtanShifted.hi) = q11EdgeS004G039082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F01AtanShifted.lo) = q11EdgeS004G039082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082F01AtanValue_exact : atanI q11EdgeS004G039082F01AtanArgument = q11EdgeS004G039082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082F01AtanArgument q11EdgeS004G039082F01AtanMagnitude q11EdgeS004G039082F01AtanPositive q11EdgeS004G039082F01AtanValue
    q11EdgeS004G039082F01AtanMagnitude_exact q11EdgeS004G039082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F01AtanArgument = N3.frac (22465982119908064830061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (22465982119908064830061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22465982119908064830061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F01AtanPositive.lo = N3.frac (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc9ecc0346d1d556
  have hBridge10 : q11EdgeS004G039082F01AtanPositive.hi = N3.frac (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd03c857f6d5def6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1370665556268 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211421325946257726262436941837830499918169645688783671218315292053664197547740211184193549604597643506782883640412986789756408230859382907645687700917645503177601056768 rfl
  have hInt13 : (273902634107340644714123527586018056361852467901041934378703969615824051706493053066735420625929914973216934480384740514557306869066268652655084094248887745566132839943 : Int) * 1099511627776 < ((1370665556268 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8296116942779570710350631937221337960651609524253243610513966143718411788410323750680182289925787494614622785155390285752113744880524610513438827082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G039082F01AtanPositive.lo) = N3.frac (1370665556268) 1099511627776 := root129_rdn_cert (1370665556268 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1370665556270 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211605714456118166682338430287835149847971856277065714615266995438738541158098715884704180523141163496346115560574329652392562657936464672853969133981535917718963748863 rfl
  have hInt17 : (273902634107540644264690988830475036657638316628841522125154275108573828602857451477383365391112993137274401328511455653149832887338510612515284125068436490588266256889 : Int) * 1099511627776 ≤ (1370665556270 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8111728432919130290449143487216688030849398935971200213562262758644068178051819050169551371382267505051390864994047423115959317803442845305157394018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G039082F01AtanPositive.hi) = N3.frac (1370665556270) 1099511627776 := root129_rup_cert (1370665556270 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082F01AtanValue.lo = N3.frac (342666389067) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G039082F01AtanValue.hi = N3.frac (685332778135) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1370665556268 : Int) * 274877906944 = (342666389067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082F01AtanPositive.lo) = q11EdgeS004G039082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1370665556270 : Int) * 549755813888 = (685332778135 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082F01AtanPositive.hi) = q11EdgeS004G039082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082F01 : EV := ⟨⟨((1057107456455 : Rat) / 549755813888), ((2114214915705 : Rat) / 1099511627776)⟩, ⟨((2628015791647 : Rat) / 2199023255552), ((1314007896715 : Rat) / 1099511627776)⟩, ⟨((342666389067 : Rat) / 274877906944), ((685332778135 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G039082F01AtU_exact : edge q11EdgeS004G039082F01U q11EdgeS004G039082Y = q11EdgeS004G039082F01 := by
  refine q11Edge082_exact q11EdgeS004G039082F01U q11EdgeS004G039082Y q11EdgeS004G039082F01LogArgument q11EdgeS004G039082F01AtanArgument q11EdgeS004G039082F01LogValue q11EdgeS004G039082F01AtanValue q11EdgeS004G039082F01
    q11EdgeS004G039082F01LogArgument_exact q11EdgeS004G039082F01AtanArgument_exact q11EdgeS004G039082F01LogValue_exact q11EdgeS004G039082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F01U = N3.frac (22465982119908064830061) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (22465982119908064830061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22465982119908064830061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082F01LogValue.lo = N3.frac (2628015791647) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082F01LogValue.hi = N3.frac (1314007896715) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2628015791647 : Int) * (2199023255552 : Int) = (2628015791647 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) = N3.frac (2628015791647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1314007896715 : Int) * (1099511627776 : Int) = (1314007896715 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) = N3.frac (1314007896715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082F01AtanValue.lo = N3.frac (342666389067) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G039082F01AtanValue.hi = N3.frac (685332778135) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2628015791647 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (428992536095 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) - (1 : Rat)) = N3.frac (428992536095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22465982119908064830061 : Int) * (428992536095 : Int) * (3155001165324053808496223715328000 : Int) = (1927547729096857023938308716710359 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) - (1 : Rat))) = N3.frac (1927547729096857023938308716710359) (3155001165324053808496223715328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (342666389067 : Int) * (3081055825511771297359593472 : Int) = (4042090549154740873153828125 : Int) * 1434728421974820689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.lo) = N3.frac (4042090549154740873153828125) (3081055825511771297359593472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1927547729096857023938308716710359 : Int) * 3081055825511771297359593472 + (4042090549154740873153828125 : Int) * 3155001165324053808496223715328000) * (3155001165324053808496223715328000 : Int) = (6066648451431311678047828716710359 : Int) * 3155001165324053808496223715328000 * 3081055825511771297359593472 := rfl
  have hBridge57 : ((q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.lo)) = N3.frac (6066648451431311678047828716710359) (3155001165324053808496223715328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1314007896715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (214496268939 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) - (1 : Rat)) = N3.frac (214496268939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22465982119908064830061 : Int) * (214496268939 : Int) * (7887502913310134521240559288320000 : Int) = (4818869342770565619743811587775279 : Int) * 7173642109874103445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) - (1 : Rat))) = N3.frac (4818869342770565619743811587775279) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (685332778135 : Int) * (6162111651023542594719186944 : Int) = (8084181098321277739956640625 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.hi) = N3.frac (8084181098321277739956640625) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4818869342770565619743811587775279 : Int) * 6162111651023542594719186944 + (8084181098321277739956640625 : Int) * 7887502913310134521240559288320000) * (7887502913310134521240559288320000 : Int) = (15166621148621801126888311587775279 : Int) * 7887502913310134521240559288320000 * 6162111651023542594719186944 := rfl
  have hBridge77 : ((q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.hi)) = N3.frac (15166621148621801126888311587775279) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3155001165324053808496223715328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2114214912910 : Int) * 3155001165324053808496223715328000 ≤ (6066648451431311678047828716710359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1448245527168757926579843926851584 rfl
  have hInt80 : (6066648451431311678047828716710359 : Int) * 1099511627776 < ((2114214912910 : Int)+1) * 3155001165324053808496223715328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1706755638155295881916379788476415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.lo))) = N3.frac (2114214912910) 1099511627776 := root129_rdn_cert (2114214912910 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7887502913310134521240559288320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2114214915705 : Int)-1) * 7887502913310134521240559288320000 < (15166621148621801126888311587775279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4022899592409142361797084005269503 rfl
  have hInt84 : (15166621148621801126888311587775279 : Int) * 1099511627776 ≤ (2114214915705 : Int) * 7887502913310134521240559288320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3864603320900992159443475283050496 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.hi))) = N3.frac (2114214915705) 1099511627776 := root129_rup_cert (2114214915705 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082F01.g.lo = N3.frac (1057107456455) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2114214912910 : Int) * 549755813888 = (1057107456455 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.lo))) = q11EdgeS004G039082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082F01.g.hi = N3.frac (2114214915705) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2114214915705 : Int) * 1099511627776 = (2114214915705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F01AtanValue.hi))) = q11EdgeS004G039082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082F01.l.lo = N3.frac (2628015791647) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2628015791647 : Int) * 2199023255552 = (2628015791647 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.lo) = q11EdgeS004G039082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082F01.l.hi = N3.frac (1314007896715) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1314007896715 : Int) * 1099511627776 = (1314007896715 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F01LogValue.hi) = q11EdgeS004G039082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082F01.a.lo = N3.frac (342666389067) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (342666389067 : Int) * 274877906944 = (342666389067 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G039082F01AtanValue.lo = q11EdgeS004G039082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082F01.a.hi = N3.frac (685332778135) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (685332778135 : Int) * 549755813888 = (685332778135 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G039082F01AtanValue.hi = q11EdgeS004G039082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082F01_exact : edge (q11EdgeS004G039082X + frequencyEdge 1) q11EdgeS004G039082Y = q11EdgeS004G039082F01 := by
  rw [q11EdgeS004G039082F01U_exact]
  exact q11EdgeS004G039082F01AtU_exact

end Li2Lean.P0.Q11Data
end
