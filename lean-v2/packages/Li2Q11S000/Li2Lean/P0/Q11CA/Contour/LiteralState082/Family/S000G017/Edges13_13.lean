/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082F04U : Rat := ((8633979687150949859989 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082F04LogArgument : Rat := ((74547081621356366761699450947116698703080121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082F04AtanArgument : Rat := ((8633979687150949859989 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082F04U_exact : q11EdgeS000G017082X + frequencyEdge 4 = q11EdgeS000G017082F04U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 2 + (9 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (8633979687150949859989 : Int) * 1250225225792208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G017082X + frequencyEdge 4) = N3.frac (8633979687150949859989) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082F04U = N3.frac (8633979687150949859989) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8633979687150949859989 : Int) * 1250225225792208805000 = (8633979687150949859989 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X + frequencyEdge 4) = q11EdgeS000G017082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082F04LogArgument_exact : q11EdgeS000G017082F04U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082F04LogArgument := by
  have hBridge1 : q11EdgeS000G017082F04U = N3.frac (8633979687150949859989) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8633979687150949859989 : Int) * (8633979687150949859989 : Int) * (1563063115207179488583807040719528025000000 : Int) = (74545605238135214018823825947116698703080121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082F04U * q11EdgeS000G017082F04U) = N3.frac (74545605238135214018823825947116698703080121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04U ^ 2) = (q11EdgeS000G017082F04U * q11EdgeS000G017082F04U) := pow_two q11EdgeS000G017082F04U
  have hBridge8 : (q11EdgeS000G017082F04U ^ 2) = N3.frac (74545605238135214018823825947116698703080121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74545605238135214018823825947116698703080121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (74547081621356366761699450947116698703080121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082F04U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (74547081621356366761699450947116698703080121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082F04LogArgument = N3.frac (74547081621356366761699450947116698703080121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74547081621356366761699450947116698703080121 : Int) * 1563063115207179488583807040719528025000000 = (74547081621356366761699450947116698703080121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082F04U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082F04AtanArgument_exact : q11EdgeS000G017082F04U / q11EdgeS000G017082Y = q11EdgeS000G017082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G017082F04U = N3.frac (8633979687150949859989) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8633979687150949859989 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (8633979687150949859989 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082F04U / q11EdgeS000G017082Y) = N3.frac (8633979687150949859989) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082F04AtanArgument = N3.frac (8633979687150949859989) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8633979687150949859989 : Int) * 38423732525000000000 = (8633979687150949859989 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082F04U / q11EdgeS000G017082Y) = q11EdgeS000G017082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082F04LogK : Int := 6
def q11EdgeS000G017082F04LogDown : Rat := ((25604954341 : Rat) / 34359738368)
def q11EdgeS000G017082F04LogUp : Rat := ((819358538913 : Rat) / 1099511627776)
def q11EdgeS000G017082F04LogY : Rat := ((-8754784027 : Rat) / 59964692709)
theorem q11EdgeS000G017082F04LogK_exact : logRed q11EdgeS000G017082F04LogArgument = q11EdgeS000G017082F04LogK := by
  have hBridge1 : q11EdgeS000G017082F04LogArgument = N3.frac (74547081621356366761699450947116698703080121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (561084950333926049390996556681648566566281 : Int) * 74547081621356366761699450947116698703080121 + (-26759793115272756074144073149184092785917896 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082F04LogArgument.num = (74547081621356366761699450947116698703080121 : Int) ∧ q11EdgeS000G017082F04LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (561084950333926049390996556681648566566281) (-26759793115272756074144073149184092785917896) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74547081621356366761699450947116698703080121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74547081621356366761699450947116698703080121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74547081621356366761699450947116698703080121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50018019686629743634681825303024896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74547081621356366761699450947116698703080121 : Int) * 1 * (50018019686629743634681825303024896800000000 : Int) = (74547081621356366761699450947116698703080121 : Int) * 1563063115207179488583807040719528025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082F04LogArgument / pow2z (5 : Int)) = N3.frac (74547081621356366761699450947116698703080121) (50018019686629743634681825303024896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50018019686629743634681825303024896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50018019686629743634681825303024896799999999 rfl
  have hInt41 : (4 : Int) * 50018019686629743634681825303024896800000000 < (74547081621356366761699450947116698703080121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23569166117550125746371051629250508909240362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G017082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74547081621356366761699450947116698703080121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G017082F04LogDown_exact : rdn (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK) = q11EdgeS000G017082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogArgument = N3.frac (74547081621356366761699450947116698703080121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100036039373259487269363650606049793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74547081621356366761699450947116698703080121 : Int) * 1 * (100036039373259487269363650606049793600000000 : Int) = (74547081621356366761699450947116698703080121 : Int) * 1563063115207179488583807040719528025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK) = N3.frac (74547081621356366761699450947116698703080121) (100036039373259487269363650606049793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100036039373259487269363650606049793600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819358538912 : Int) * 100036039373259487269363650606049793600000000 ≤ (74547081621356366761699450947116698703080121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30674411069359862374324092839803382457040896 rfl
  have hInt18 : (74547081621356366761699450947116698703080121 : Int) * 1099511627776 < ((819358538912 : Int)+1) * 100036039373259487269363650606049793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69361628303899624895039557766246411142959103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK)) = N3.frac (819358538912) 1099511627776 := root129_rdn_cert (819358538912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F04LogDown = N3.frac (25604954341) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819358538912 : Int) * 34359738368 = (25604954341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK)) = q11EdgeS000G017082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F04LogUp_exact : rup (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK) = q11EdgeS000G017082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogArgument = N3.frac (74547081621356366761699450947116698703080121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100036039373259487269363650606049793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74547081621356366761699450947116698703080121 : Int) * 1 * (100036039373259487269363650606049793600000000 : Int) = (74547081621356366761699450947116698703080121 : Int) * 1563063115207179488583807040719528025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK) = N3.frac (74547081621356366761699450947116698703080121) (100036039373259487269363650606049793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100036039373259487269363650606049793600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819358538913 : Int)-1) * 100036039373259487269363650606049793600000000 < (74547081621356366761699450947116698703080121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30674411069359862374324092839803382457040895 rfl
  have hInt18 : (74547081621356366761699450947116698703080121 : Int) * 1099511627776 ≤ (819358538913 : Int) * 100036039373259487269363650606049793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69361628303899624895039557766246411142959104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK)) = N3.frac (819358538913) 1099511627776 := root129_rup_cert (819358538913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F04LogUp = N3.frac (819358538913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819358538913 : Int) * 1099511627776 = (819358538913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082F04LogArgument / pow2z q11EdgeS000G017082F04LogK)) = q11EdgeS000G017082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F04LogY_exact : logCoordinate q11EdgeS000G017082F04LogDown = q11EdgeS000G017082F04LogY := by
  have hBridge1 : q11EdgeS000G017082F04LogDown = N3.frac (25604954341) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25604954341 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8754784027 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082F04LogDown - (1 : Rat)) = N3.frac (-8754784027) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25604954341 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59964692709 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082F04LogDown + (1 : Rat)) = N3.frac (59964692709) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8754784027 : Int) * 34359738368 * (59964692709 : Int) = (-8754784027 : Int) * 34359738368 * (59964692709 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082F04LogDown - (1 : Rat)) / (q11EdgeS000G017082F04LogDown + (1 : Rat))) = N3.frac (-8754784027) (59964692709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082F04LogDown = ((q11EdgeS000G017082F04LogDown - (1 : Rat)) / (q11EdgeS000G017082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082F04LogDown = N3.frac (-8754784027) (59964692709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt23 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8754784027 : Int) * 59964692709 = (-8754784027 : Int) * 59964692709 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082F04LogDown = q11EdgeS000G017082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082F04LogH0 : Rat := ((7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444 : Rat) / 7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345)
def q11EdgeS000G017082F04LogH1 : Rat := ((658558700180157749428253277756608529924554697500577724029832708897176523549353454915531 : Rat) / 1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745)
def q11EdgeS000G017082F04LogH2 : Rat := ((110159721452817750323162691043204799535135479950254252036594750304 : Rat) / 542400978618630507917045501405102408147641851630131616053298911145)
def q11EdgeS000G017082F04LogH3 : Rat := ((4382538935968230342231898340636124350088935 : Rat) / 30168883305581459612787925452391882592006109)
def q11EdgeS000G017082F04LogH4 : Rat := ((135499071645681832916 : Rat) / 1198588123894932586227)
def q11EdgeS000G017082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F04LogP1 : Rat := ((76646243359414336729 : Rat) / 3595764371684797758681)
def q11EdgeS000G017082F04LogP2 : Rat := ((5874646621110566310408183740346998419441 : Rat) / 12929521416677768405480539479596521110859761)
def q11EdgeS000G017082F04LogP3 : Rat := ((450269594572201614138874239980215033467469603392398353948489 : Rat) / 46491512453025472107175328691865920698369301568296995661711335241)
def q11EdgeS000G017082F04LogP4 : Rat := ((34511472922925793644683972390950550104633768153232513090783440081774552166752481 : Rat) / 167172524064329087283956983956821062462397026549446544112308349021710401272848608977121)
def q11EdgeS000G017082F04LogP5 : Rat := ((2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649 : Rat) / 601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401)
def q11EdgeS000G017082F04LogP6 : Rat := ((202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121 : Rat) / 2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081)
theorem q11EdgeS000G017082F04LogH6_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 6 0 = q11EdgeS000G017082F04LogH6 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082F04LogH5_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 5 1 = q11EdgeS000G017082F04LogH5 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76646243359414336729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3595764371684797758681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH6)) = q11EdgeS000G017082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 5 0 q11EdgeS000G017082F04LogH6 q11EdgeS000G017082F04LogH5 q11EdgeS000G017082F04LogH6_exact hBridge32
theorem q11EdgeS000G017082F04LogH4_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 4 2 = q11EdgeS000G017082F04LogH4 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH4 = N3.frac (135499071645681832916) (1198588123894932586227) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76646243359414336729 : Int) * (1 : Int) * (3595764371684797758681 : Int) = (6967840305401303339 : Int) * 3595764371684797758681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH5) = N3.frac (6967840305401303339) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1198588123894932586227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3595764371684797758681 + (6967840305401303339 : Int) * 9) * (1198588123894932586227 : Int) = (135499071645681832916 : Int) * 9 * 3595764371684797758681 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH5)) = N3.frac (135499071645681832916) (1198588123894932586227) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1198588123894932586227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1198588123894932586227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135499071645681832916 : Int) * 1198588123894932586227 = (135499071645681832916 : Int) * 1198588123894932586227 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH5)) = q11EdgeS000G017082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 4 1 q11EdgeS000G017082F04LogH5 q11EdgeS000G017082F04LogH4 q11EdgeS000G017082F04LogH5_exact hBridge32
theorem q11EdgeS000G017082F04LogH3_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 3 3 = q11EdgeS000G017082F04LogH3 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH3 = N3.frac (4382538935968230342231898340636124350088935) (30168883305581459612787925452391882592006109) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F04LogH4 = N3.frac (135499071645681832916) (1198588123894932586227) := rfl
  have hInt19 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1198588123894932586227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4309840472225922801826846493198840370286587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76646243359414336729 : Int) * (135499071645681832916 : Int) * (4309840472225922801826846493198840370286587 : Int) = (10385494820329648629293121062469139971764 : Int) * 3595764371684797758681 * 1198588123894932586227 := rfl
  have hBridge23 : ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH4) = N3.frac (10385494820329648629293121062469139971764) (4309840472225922801826846493198840370286587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4309840472225922801826846493198840370286587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30168883305581459612787925452391882592006109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4309840472225922801826846493198840370286587 + (10385494820329648629293121062469139971764 : Int) * 7) * (30168883305581459612787925452391882592006109 : Int) = (4382538935968230342231898340636124350088935 : Int) * 7 * 4309840472225922801826846493198840370286587 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH4)) = N3.frac (4382538935968230342231898340636124350088935) (30168883305581459612787925452391882592006109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30168883305581459612787925452391882592006109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30168883305581459612787925452391882592006109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4382538935968230342231898340636124350088935 : Int) * 30168883305581459612787925452391882592006109 = (4382538935968230342231898340636124350088935 : Int) * 30168883305581459612787925452391882592006109 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH4)) = q11EdgeS000G017082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 3 2 q11EdgeS000G017082F04LogH4 q11EdgeS000G017082F04LogH3 q11EdgeS000G017082F04LogH4_exact hBridge32
theorem q11EdgeS000G017082F04LogH2_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 2 4 = q11EdgeS000G017082F04LogH2 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH2 = N3.frac (110159721452817750323162691043204799535135479950254252036594750304) (542400978618630507917045501405102408147641851630131616053298911145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F04LogH3 = N3.frac (4382538935968230342231898340636124350088935) (30168883305581459612787925452391882592006109) := rfl
  have hInt19 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30168883305581459612787925452391882592006109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108480195723726101583409100281020481629528370326026323210659782229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76646243359414336729 : Int) * (4382538935968230342231898340636124350088935 : Int) * (108480195723726101583409100281020481629528370326026323210659782229 : Int) = (335905145818329747950718152436863581121421924845585765186993615 : Int) * 3595764371684797758681 * 30168883305581459612787925452391882592006109 := rfl
  have hBridge23 : ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH3) = N3.frac (335905145818329747950718152436863581121421924845585765186993615) (108480195723726101583409100281020481629528370326026323210659782229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108480195723726101583409100281020481629528370326026323210659782229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (542400978618630507917045501405102408147641851630131616053298911145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108480195723726101583409100281020481629528370326026323210659782229 + (335905145818329747950718152436863581121421924845585765186993615 : Int) * 5) * (542400978618630507917045501405102408147641851630131616053298911145 : Int) = (110159721452817750323162691043204799535135479950254252036594750304 : Int) * 5 * 108480195723726101583409100281020481629528370326026323210659782229 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH3)) = N3.frac (110159721452817750323162691043204799535135479950254252036594750304) (542400978618630507917045501405102408147641851630131616053298911145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (542400978618630507917045501405102408147641851630131616053298911145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (542400978618630507917045501405102408147641851630131616053298911145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110159721452817750323162691043204799535135479950254252036594750304 : Int) * 542400978618630507917045501405102408147641851630131616053298911145 = (110159721452817750323162691043204799535135479950254252036594750304 : Int) * 542400978618630507917045501405102408147641851630131616053298911145 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH3)) = q11EdgeS000G017082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 2 3 q11EdgeS000G017082F04LogH3 q11EdgeS000G017082F04LogH2 q11EdgeS000G017082F04LogH3_exact hBridge32
theorem q11EdgeS000G017082F04LogH1_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 1 5 = q11EdgeS000G017082F04LogH1 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH1 = N3.frac (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531) (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F04LogH2 = N3.frac (110159721452817750323162691043204799535135479950254252036594750304) (542400978618630507917045501405102408147641851630131616053298911145) := rfl
  have hInt19 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542400978618630507917045501405102408147641851630131616053298911145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76646243359414336729 : Int) * (110159721452817750323162691043204799535135479950254252036594750304 : Int) * (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) = (8443328818877965546198340146748842570788483141618941370855796034969407488275531115616 : Int) * 3595764371684797758681 * 542400978618630507917045501405102408147641851630131616053298911145 := rfl
  have hBridge23 : ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH2) = N3.frac (8443328818877965546198340146748842570788483141618941370855796034969407488275531115616) (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 + (8443328818877965546198340146748842570788483141618941370855796034969407488275531115616 : Int) * 3) * (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) = (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531 : Int) * 3 * 1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH2)) = N3.frac (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531) (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531 : Int) * 1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 = (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531 : Int) * 1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH2)) = q11EdgeS000G017082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 1 4 q11EdgeS000G017082F04LogH2 q11EdgeS000G017082F04LogH1 q11EdgeS000G017082F04LogH2_exact hBridge32
theorem q11EdgeS000G017082F04LogH0_exact : hsum (q11EdgeS000G017082F04LogY ^ 2) 0 6 = q11EdgeS000G017082F04LogH0 := by
  have hBridge1 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt2 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge6 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge8 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F04LogH0 = N3.frac (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444) (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F04LogH1 = N3.frac (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531) (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745) := rfl
  have hInt19 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76646243359414336729 : Int) * (658558700180157749428253277756608529924554697500577724029832708897176523549353454915531 : Int) * (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) = (50476050400467953063374782109824543038381854890758347889228873831975981914967004670666254395283179085838099 : Int) * 3595764371684797758681 * 1950346114083839351646164812829579062061298643076876347976930738586621348183233771399745 := rfl
  have hBridge23 : ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH1) = N3.frac (50476050400467953063374782109824543038381854890758347889228873831975981914967004670666254395283179085838099) (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 + (50476050400467953063374782109824543038381854890758347889228873831975981914967004670666254395283179085838099 : Int) * 1) * (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) = (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444 : Int) * 1 * 7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH1)) = N3.frac (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444) (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444 : Int) * 7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 = (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444 : Int) * 7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F04LogY ^ 2) * q11EdgeS000G017082F04LogH1)) = q11EdgeS000G017082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 0 5 q11EdgeS000G017082F04LogH1 q11EdgeS000G017082F04LogH0 q11EdgeS000G017082F04LogH1_exact hBridge32
theorem q11EdgeS000G017082F04LogP0_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F04LogP0 := by
  have hBridge1 : q11EdgeS000G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082F04LogP1_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F04LogP1 := by
  have hBridge1 : q11EdgeS000G017082F04LogP1 = N3.frac (76646243359414336729) (3595764371684797758681) := rfl
  have hBridge2 : q11EdgeS000G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt4 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge8 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge10 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76646243359414336729 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 1 * 3595764371684797758681 := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogP0 * (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76646243359414336729 : Int) * 3595764371684797758681 = (76646243359414336729 : Int) * 3595764371684797758681 := rfl
  have hBridge19 : (q11EdgeS000G017082F04LogP0 * (q11EdgeS000G017082F04LogY ^ 2)) = q11EdgeS000G017082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 0 q11EdgeS000G017082F04LogP0 q11EdgeS000G017082F04LogP1 q11EdgeS000G017082F04LogP0_exact hBridge19
theorem q11EdgeS000G017082F04LogP2_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F04LogP2 := by
  have hBridge1 : q11EdgeS000G017082F04LogP2 = N3.frac (5874646621110566310408183740346998419441) (12929521416677768405480539479596521110859761) := rfl
  have hBridge2 : q11EdgeS000G017082F04LogP1 = N3.frac (76646243359414336729) (3595764371684797758681) := rfl
  have hBridge3 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt4 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge8 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge10 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge9.trans hBridge8
  have hInt11 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12929521416677768405480539479596521110859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76646243359414336729 : Int) * (76646243359414336729 : Int) * (12929521416677768405480539479596521110859761 : Int) = (5874646621110566310408183740346998419441 : Int) * 3595764371684797758681 * 3595764371684797758681 := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogP1 * (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (5874646621110566310408183740346998419441) (12929521416677768405480539479596521110859761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12929521416677768405480539479596521110859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12929521416677768405480539479596521110859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5874646621110566310408183740346998419441 : Int) * 12929521416677768405480539479596521110859761 = (5874646621110566310408183740346998419441 : Int) * 12929521416677768405480539479596521110859761 := rfl
  have hBridge19 : (q11EdgeS000G017082F04LogP1 * (q11EdgeS000G017082F04LogY ^ 2)) = q11EdgeS000G017082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 1 q11EdgeS000G017082F04LogP1 q11EdgeS000G017082F04LogP2 q11EdgeS000G017082F04LogP1_exact hBridge19
theorem q11EdgeS000G017082F04LogP3_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F04LogP3 := by
  have hBridge1 : q11EdgeS000G017082F04LogP3 = N3.frac (450269594572201614138874239980215033467469603392398353948489) (46491512453025472107175328691865920698369301568296995661711335241) := rfl
  have hBridge2 : q11EdgeS000G017082F04LogP2 = N3.frac (5874646621110566310408183740346998419441) (12929521416677768405480539479596521110859761) := rfl
  have hBridge3 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt4 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge8 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge10 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge9.trans hBridge8
  have hInt11 : (12929521416677768405480539479596521110859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46491512453025472107175328691865920698369301568296995661711335241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5874646621110566310408183740346998419441 : Int) * (76646243359414336729 : Int) * (46491512453025472107175328691865920698369301568296995661711335241 : Int) = (450269594572201614138874239980215033467469603392398353948489 : Int) * 12929521416677768405480539479596521110859761 * 3595764371684797758681 := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogP2 * (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (450269594572201614138874239980215033467469603392398353948489) (46491512453025472107175328691865920698369301568296995661711335241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46491512453025472107175328691865920698369301568296995661711335241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46491512453025472107175328691865920698369301568296995661711335241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450269594572201614138874239980215033467469603392398353948489 : Int) * 46491512453025472107175328691865920698369301568296995661711335241 = (450269594572201614138874239980215033467469603392398353948489 : Int) * 46491512453025472107175328691865920698369301568296995661711335241 := rfl
  have hBridge19 : (q11EdgeS000G017082F04LogP2 * (q11EdgeS000G017082F04LogY ^ 2)) = q11EdgeS000G017082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 2 q11EdgeS000G017082F04LogP2 q11EdgeS000G017082F04LogP3 q11EdgeS000G017082F04LogP2_exact hBridge19
theorem q11EdgeS000G017082F04LogP4_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F04LogP4 := by
  have hBridge1 : q11EdgeS000G017082F04LogP4 = N3.frac (34511472922925793644683972390950550104633768153232513090783440081774552166752481) (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121) := rfl
  have hBridge2 : q11EdgeS000G017082F04LogP3 = N3.frac (450269594572201614138874239980215033467469603392398353948489) (46491512453025472107175328691865920698369301568296995661711335241) := rfl
  have hBridge3 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt4 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge8 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge10 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge9.trans hBridge8
  have hInt11 : (46491512453025472107175328691865920698369301568296995661711335241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (450269594572201614138874239980215033467469603392398353948489 : Int) * (76646243359414336729 : Int) * (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 : Int) = (34511472922925793644683972390950550104633768153232513090783440081774552166752481 : Int) * 46491512453025472107175328691865920698369301568296995661711335241 * 3595764371684797758681 := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogP3 * (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (34511472922925793644683972390950550104633768153232513090783440081774552166752481) (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34511472922925793644683972390950550104633768153232513090783440081774552166752481 : Int) * 167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 = (34511472922925793644683972390950550104633768153232513090783440081774552166752481 : Int) * 167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 := rfl
  have hBridge19 : (q11EdgeS000G017082F04LogP3 * (q11EdgeS000G017082F04LogY ^ 2)) = q11EdgeS000G017082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 3 q11EdgeS000G017082F04LogP3 q11EdgeS000G017082F04LogP4 q11EdgeS000G017082F04LogP3_exact hBridge19
theorem q11EdgeS000G017082F04LogP5_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F04LogP5 := by
  have hBridge1 : q11EdgeS000G017082F04LogP5 = N3.frac (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649) (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401) := rfl
  have hBridge2 : q11EdgeS000G017082F04LogP4 = N3.frac (34511472922925793644683972390950550104633768153232513090783440081774552166752481) (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121) := rfl
  have hBridge3 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt4 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge8 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge10 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge9.trans hBridge8
  have hInt11 : (167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34511472922925793644683972390950550104633768153232513090783440081774552166752481 : Int) * (76646243359414336729 : Int) * (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 : Int) = (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649 : Int) * 167172524064329087283956983956821062462397026549446544112308349021710401272848608977121 * 3595764371684797758681 := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogP4 * (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649) (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649 : Int) * 601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 = (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649 : Int) * 601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 := rfl
  have hBridge19 : (q11EdgeS000G017082F04LogP4 * (q11EdgeS000G017082F04LogY ^ 2)) = q11EdgeS000G017082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 4 q11EdgeS000G017082F04LogP4 q11EdgeS000G017082F04LogP5 q11EdgeS000G017082F04LogP4_exact hBridge19
theorem q11EdgeS000G017082F04LogP6_exact : (q11EdgeS000G017082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F04LogP6 := by
  have hBridge1 : q11EdgeS000G017082F04LogP6 = N3.frac (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121) (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081) := rfl
  have hBridge2 : q11EdgeS000G017082F04LogP5 = N3.frac (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649) (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401) := rfl
  have hBridge3 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hInt4 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge8 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge10 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge9.trans hBridge8
  have hInt11 : (601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2645174752342408800792520466972100298013875467572947764106895538725372076557001367903235764530174649 : Int) * (76646243359414336729 : Int) * (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 : Int) = (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121 : Int) * 601113005955134013866899778442603939247100493778863539711938028607228920532252839637554302923652036808137401 * 3595764371684797758681 := rfl
  have hBridge15 : (q11EdgeS000G017082F04LogP5 * (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121) (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121 : Int) * 2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 = (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121 : Int) * 2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 := rfl
  have hBridge19 : (q11EdgeS000G017082F04LogP5 * (q11EdgeS000G017082F04LogY ^ 2)) = q11EdgeS000G017082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04LogY ^ 2) 5 q11EdgeS000G017082F04LogP5 q11EdgeS000G017082F04LogP6 q11EdgeS000G017082F04LogP5_exact hBridge19
def q11EdgeS000G017082F04LogPositive : QI := ⟨((1062343588933 : Rat) / 274877906944), ((1062343588949 : Rat) / 274877906944)⟩
theorem q11EdgeS000G017082F04LogPositive_exact : logPos q11EdgeS000G017082F04LogArgument q11EdgeS000G017082F04LogK = q11EdgeS000G017082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082F04LogArgument q11EdgeS000G017082F04LogK q11EdgeS000G017082F04LogDown q11EdgeS000G017082F04LogUp q11EdgeS000G017082F04LogY q11EdgeS000G017082F04LogH0 q11EdgeS000G017082F04LogP6 q11EdgeS000G017082F04LogPositive
    q11EdgeS000G017082F04LogDown_exact q11EdgeS000G017082F04LogUp_exact q11EdgeS000G017082F04LogY_exact q11EdgeS000G017082F04LogH0_exact q11EdgeS000G017082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04LogDown = N3.frac (25604954341) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G017082F04LogUp = N3.frac (819358538913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082F04LogY = N3.frac (-8754784027) (59964692709) := rfl
  have hBridge7 : q11EdgeS000G017082F04LogH0 = N3.frac (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444) (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345) := rfl
  have hBridge8 : q11EdgeS000G017082F04LogP6 = N3.frac (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121) (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25604954341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25604954340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59964692709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59964692708 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8754784027 : Int) * 1 < (0 : Int) * 59964692709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8754784026 rfl
  have hBridge16 : q11EdgeS000G017082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082F04LogY) = N3.frac (8754784027) (59964692709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8754784027) (59964692709))
  have hInt18 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8754784027 : Int) * (7063461119877031448177205530606870500921220948977499644528505874249646721457916800442133121837890275180774444 : Int) * (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) = (-61839076587634967126678477244853089477922593949445995870316341174056477727412688157205733592874006664531278639821005988 : Int) * 59964692709 * 7012985069476563495113830748497045957882839094086741296639277000417670739542949795771466867442607096094936345 := rfl
  have hBridge22 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0) = N3.frac (-61839076587634967126678477244853089477922593949445995870316341174056477727412688157205733592874006664531278639821005988) (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61839076587634967126678477244853089477922593949445995870316341174056477727412688157205733592874006664531278639821005988 : Int) * (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) = (-123678153175269934253356954489706178955845187898891991740632682348112955454825376314411467185748013329062557279642011976 : Int) * 1 * 420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) = N3.frac (-123678153175269934253356954489706178955845187898891991740632682348112955454825376314411467185748013329062557279642011976) (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129611328487204174642874627794325847495683049583087789466870677178474853849535863498893153739962561011268254696971608956379402529916282461429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8754784027 : Int) * (202742707796214813296325814529033106842878696018055061770579561496604191551471269175115865500557738741217652776865383121 : Int) * (129611328487204174642874627794325847495683049583087789466870677178474853849535863498893153739962561011268254696971608956379402529916282461429 : Int) = (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * 59964692709 * 2161460730169822550784892537892749255340523178984340577734864502671937703859665141987064122186004030194825269657692776427088528081 := rfl
  have hBridge32 : ((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) = N3.frac (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267) (129611328487204174642874627794325847495683049583087789466870677178474853849535863498893153739962561011268254696971608956379402529916282461429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (59964692709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8754784027 : Int) * (-8754784027 : Int) * (3595764371684797758681 : Int) = (76646243359414336729 : Int) * 59964692709 * 59964692709 := rfl
  have hBridge37 : (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) = N3.frac (76646243359414336729) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082F04LogY ^ 2) = (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogY) := pow_two q11EdgeS000G017082F04LogY
  have hBridge39 : (q11EdgeS000G017082F04LogY ^ 2) = N3.frac (76646243359414336729) (3595764371684797758681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3595764371684797758681 - (76646243359414336729 : Int) * 1) * (3595764371684797758681 : Int) = (3519118128325383421952 : Int) * 1 * 3595764371684797758681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2)) = N3.frac (3519118128325383421952) (3595764371684797758681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (129611328487204174642874627794325847495683049583087789466870677178474853849535863498893153739962561011268254696971608956379402529916282461429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3595764371684797758681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (126848571977463088008298482520441901955873633526298686368286262903962533226790472778653704011458951601222288058511634649576963959984559751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3519118128325383421952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * 3595764371684797758681 * (126848571977463088008298482520441901955873633526298686368286262903962533226790472778653704011458951601222288058511634649576963959984559751168 : Int) = (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * 129611328487204174642874627794325847495683049583087789466870677178474853849535863498893153739962561011268254696971608956379402529916282461429 * (3519118128325383421952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))) = N3.frac (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267) (126848571977463088008298482520441901955873633526298686368286262903962533226790472778653704011458951601222288058511634649576963959984559751168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (126848571977463088008298482520441901955873633526298686368286262903962533226790472778653704011458951601222288058511634649576963959984559751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * (63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 : Int) = (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * 1 * 126848571977463088008298482520441901955873633526298686368286262903962533226790472778653704011458951601222288058511634649576963959984559751168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2)))) = N3.frac (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267) (63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G017082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G017082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819358538913 : Int) * 34359738368 - (25604954341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G017082F04LogUp - q11EdgeS000G017082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819358538912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25604954341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (819358538912 : Int) = (1 : Int) * 1099511627776 * (25604954341 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082F04LogUp - q11EdgeS000G017082F04LogDown) / q11EdgeS000G017082F04LogDown) = N3.frac (1) (819358538912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123678153175269934253356954489706178955845187898891991740632682348112955454825376314411467185748013329062557279642011976 : Int) * 63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 - (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * 420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605) * (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) = (-652857046437467913131020367190144137687415983150350313429981959397333726658284840880036086530678729568755697301233776749737604250133385235073 : Int) * 420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 * 63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) = N3.frac (-652857046437467913131020367190144137687415983150350313429981959397333726658284840880036086530678729568755697301233776749737604250133385235073) (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-652857046437467913131020367190144137687415983150350313429981959397333726658284840880036086530678729568755697301233776749737604250133385235073 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440) * (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 : Int) = (818180046663959866098044625826515970362988238511329439544520378888999381775789062363267885903931216616843555739172089397529738378374730394663939130619094863 : Int) * 2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogK : Rat) * L2.lo)) = N3.frac (818180046663959866098044625826515970362988238511329439544520378888999381775789062363267885903931216616843555739172089397529738378374730394663939130619094863) (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123678153175269934253356954489706178955845187898891991740632682348112955454825376314411467185748013329062557279642011976 : Int) * 63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 + (1774968619805029818507460458826543571542218806597456958395568283523134590936069015723721845158563250722851393061333251276966208267 : Int) * 420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605) * (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) = (-652857046313220109744668279894621905569557933142394996968159972309643946811665419514511255430018200407656269750634179235444276660745750656383 : Int) * 420531494663967145461827883809460824458695002501403380844154459749976890550233759610850318296370771211155691818840608605 * 63424285988731544004149241260220950977936816763149343184143131451981266613395236389326852005729475800611144029255817324788481979992279875584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) = N3.frac (-652857046313220109744668279894621905569557933142394996968159972309643946811665419514511255430018200407656269750634179235444276660745750656383) (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819358538912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-652857046313220109744668279894621905569557933142394996968159972309643946811665419514511255430018200407656269750634179235444276660745750656383 : Int) * 819358538912 + (1 : Int) * 2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440) * (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) = (-652857046310510856219888673795556367203544149937730059060286723737399732395567370892007717265992608701905115403870861225355013904852933883263 : Int) * 2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 * 819358538912 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogUp - q11EdgeS000G017082F04LogDown) / q11EdgeS000G017082F04LogDown)) = N3.frac (-652857046310510856219888673795556367203544149937730059060286723737399732395567370892007717265992608701905115403870861225355013904852933883263) (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-652857046310510856219888673795556367203544149937730059060286723737399732395567370892007717265992608701905115403870861225355013904852933883263 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440) * (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 : Int) = (818180046676067434545582123676192235576453278134329265410748670131617499712055725685043745284033290334781904587378238064151035317406729314152424582870374577 : Int) * 2219850009605604040145223444107733284227788586710227011445009600819344331468833273626439820200531653021390041023953606367596869299729795645440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogUp - q11EdgeS000G017082F04LogDown) / q11EdgeS000G017082F04LogDown)) + ((q11EdgeS000G017082F04LogK : Rat) * L2.hi)) = N3.frac (818180046676067434545582123676192235576453278134329265410748670131617499712055725685043745284033290334781904587378238064151035317406729314152424582870374577) (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249374355732 : Int) * 211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 ≤ (818180046663959866098044625826515970362988238511329439544520378888999381775789062363267885903931216616843555739172089397529738378374730394663939130619094863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156508071974411718119824123719584303846665315487266570946162991878954436977376994833847620955011036226452755594233633280704317041158009995183275444889714688 rfl
  have hInt115 : (818180046663959866098044625826515970362988238511329439544520378888999381775789062363267885903931216616843555739172089397529738378374730394663939130619094863 : Int) * 1099511627776 < ((4249374355732 : Int)+1) * 211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55193322069091474795636791283976075584848336046835583923394350728481202544110553386447314290553582172346190884033426652728917106841734004816724555110285311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogK : Rat) * L2.lo))) = N3.frac (4249374355732) 1099511627776 := root129_rdn_cert (4249374355732 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249374355796 : Int)-1) * 211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 < (818180046676067434545582123676192235576453278134329265410748670131617499712055725685043745284033290334781904587378238064151035317406729314152424582870374577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131732539395002083941436597984510228814181175180048543958103003664609960453591870992576079127982310006996385512043013057729927435031946888883357564117450751 rfl
  have hInt119 : (818180046676067434545582123676192235576453278134329265410748670131617499712055725685043745284033290334781904587378238064151035317406729314152424582870374577 : Int) * 1099511627776 ≤ (4249374355796 : Int) * 211701394043503192915460915003560379431513651534102154869557342607435639521487548220294935245564618398798946478267059933433234147999744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79968854648501108974024317019050150617332476354053610911454338942825679067895677227718856117582308391802560966224046875703306712967797111116642435882549248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogUp - q11EdgeS000G017082F04LogDown) / q11EdgeS000G017082F04LogDown)) + ((q11EdgeS000G017082F04LogK : Rat) * L2.hi))) = N3.frac (4249374355796) 1099511627776 := root129_rup_cert (4249374355796 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082F04LogPositive.lo = N3.frac (1062343588933) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G017082F04LogPositive.hi = N3.frac (1062343588949) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249374355732 : Int) * 274877906944 = (1062343588933 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogK : Rat) * L2.lo))) = q11EdgeS000G017082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249374355796 : Int) * 274877906944 = (1062343588949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082F04LogY * q11EdgeS000G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F04LogY) * q11EdgeS000G017082F04LogP6) / ((1 : Rat) - (q11EdgeS000G017082F04LogY ^ 2))))) + ((q11EdgeS000G017082F04LogUp - q11EdgeS000G017082F04LogDown) / q11EdgeS000G017082F04LogDown)) + ((q11EdgeS000G017082F04LogK : Rat) * L2.hi))) = q11EdgeS000G017082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082F04LogValue : QI := ⟨((1062343588933 : Rat) / 274877906944), ((1062343588949 : Rat) / 274877906944)⟩
theorem q11EdgeS000G017082F04LogValue_exact : logI q11EdgeS000G017082F04LogArgument = q11EdgeS000G017082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082F04LogArgument q11EdgeS000G017082F04LogK q11EdgeS000G017082F04LogPositive q11EdgeS000G017082F04LogValue q11EdgeS000G017082F04LogK_exact q11EdgeS000G017082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04LogArgument = N3.frac (74547081621356366761699450947116698703080121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (74547081621356366761699450947116698703080121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74547081621356366761699450947116698703080120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F04LogPositive.lo = N3.frac (1062343588933) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G017082F04LogPositive.hi = N3.frac (1062343588949) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G017082F04LogValue.lo = N3.frac (1062343588933) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G017082F04LogValue.hi = N3.frac (1062343588949) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1062343588933 : Int) * 274877906944 = (1062343588933 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G017082F04LogPositive.lo = q11EdgeS000G017082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1062343588949 : Int) * 274877906944 = (1062343588949 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G017082F04LogPositive.hi = q11EdgeS000G017082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082F04AtanMagnitude : Rat := ((8633979687150949859989 : Rat) / 38423732525000000000)
def q11EdgeS000G017082F04AtanReduced : Rat := ((38423732525000000000 : Rat) / 8633979687150949859989)
def q11EdgeS000G017082F04AtanRatio : Rat := ((38423732525000000000 : Rat) / 8633979687150949859989)
def q11EdgeS000G017082F04AtanDown : Rat := ((4893148029 : Rat) / 1099511627776)
def q11EdgeS000G017082F04AtanUp : Rat := ((2446574015 : Rat) / 549755813888)
def q11EdgeS000G017082F04AtanIndex : Nat := 0
theorem q11EdgeS000G017082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082F04AtanArgument = q11EdgeS000G017082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082F04AtanArgument = N3.frac (8633979687150949859989) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (8633979687150949859989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633979687150949859989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082F04AtanMagnitude = N3.frac (8633979687150949859989) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633979687150949859989 : Int) * 38423732525000000000 = (8633979687150949859989 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082F04AtanArgument = q11EdgeS000G017082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082F04AtanMagnitude = q11EdgeS000G017082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G017082F04AtanMagnitude = N3.frac (8633979687150949859989) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (8633979687150949859989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8595555954625949859988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (8633979687150949859989 : Int) = (38423732525000000000 : Int) * 1 * (8633979687150949859989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082F04AtanMagnitude) = N3.frac (38423732525000000000) (8633979687150949859989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082F04AtanReduced = N3.frac (38423732525000000000) (8633979687150949859989) := rfl
  have hInt14 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 8633979687150949859989 = (38423732525000000000 : Int) * 8633979687150949859989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082F04AtanMagnitude) = q11EdgeS000G017082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082F04AtanIndex_exact : atIdx q11EdgeS000G017082F04AtanReduced = q11EdgeS000G017082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G017082F04AtanReduced = N3.frac (38423732525000000000) (8633979687150949859989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8633979687150949859989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633979687150949859988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 8633979687150949859989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8326589826950949859988 rfl
  have hBridge13 : q11EdgeS000G017082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082F04AtanIndex]
theorem q11EdgeS000G017082F04AtanRatio_exact : (q11EdgeS000G017082F04AtanReduced - (q11EdgeS000G017082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082F04AtanReduced * ((q11EdgeS000G017082F04AtanIndex : Rat) / 4)) = q11EdgeS000G017082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G017082F04AtanReduced = N3.frac (38423732525000000000) (8633979687150949859989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 8633979687150949859989) * (8633979687150949859989 : Int) = (38423732525000000000 : Int) * 8633979687150949859989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082F04AtanReduced - ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (8633979687150949859989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8633979687150949859989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082F04AtanReduced * ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082F04AtanReduced * ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (8633979687150949859989 : Int) = (38423732525000000000 : Int) * 8633979687150949859989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F04AtanReduced - ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F04AtanReduced * ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (8633979687150949859989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082F04AtanRatio = N3.frac (38423732525000000000) (8633979687150949859989) := rfl
  have hInt35 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8633979687150949859989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 8633979687150949859989 = (38423732525000000000 : Int) * 8633979687150949859989 := rfl
  have hBridge38 : ((q11EdgeS000G017082F04AtanReduced - ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F04AtanReduced * ((q11EdgeS000G017082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082F04AtanDown_exact : rdn q11EdgeS000G017082F04AtanRatio = q11EdgeS000G017082F04AtanDown := by
  have hBridge1 : q11EdgeS000G017082F04AtanRatio = N3.frac (38423732525000000000) (8633979687150949859989) := rfl
  have hInt2 : 0 < (8633979687150949859989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4893148029 : Int) * 8633979687150949859989 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5183677681516998688319 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((4893148029 : Int)+1) * 8633979687150949859989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3450302005633951171669 rfl
  have hBridge5 : (rdn q11EdgeS000G017082F04AtanRatio) = N3.frac (4893148029) 1099511627776 := root129_rdn_cert (4893148029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4893148029 : Int) * 1099511627776 = (4893148029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082F04AtanRatio) = q11EdgeS000G017082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082F04AtanUp_exact : rup q11EdgeS000G017082F04AtanRatio = q11EdgeS000G017082F04AtanUp := by
  have hBridge1 : q11EdgeS000G017082F04AtanRatio = N3.frac (38423732525000000000) (8633979687150949859989) := rfl
  have hInt2 : 0 < (8633979687150949859989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4893148030 : Int)-1) * 8633979687150949859989 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5183677681516998688318 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (4893148030 : Int) * 8633979687150949859989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3450302005633951171670 rfl
  have hBridge5 : (rup q11EdgeS000G017082F04AtanRatio) = N3.frac (4893148030) 1099511627776 := root129_rup_cert (4893148030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F04AtanUp = N3.frac (2446574015) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4893148030 : Int) * 549755813888 = (2446574015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082F04AtanRatio) = q11EdgeS000G017082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082F04AtanH0 : Rat := ((12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001 : Rat) / (5 * 2 ^ 400))
def q11EdgeS000G017082F04AtanH1 : Rat := ((10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757 : Rat) / (15 * 2 ^ 320))
def q11EdgeS000G017082F04AtanH2 : Rat := ((1766822070460471312466658082432516128024122555495921439771650708566012201 : Rat) / (5 * 2 ^ 240))
def q11EdgeS000G017082F04AtanH3 : Rat := ((1461479124772370624961253615368184900968386790405 : Rat) / (7 * 2 ^ 160))
def q11EdgeS000G017082F04AtanH4 : Rat := ((1208906229971110687500397 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G017082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F04AtanP1 : Rat := ((23942897633706584841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082F04AtanP2 : Rat := ((573262347098152379723684424843530995281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082F04AtanP3 : Rat := ((13725561693829435515535155820245975845537831868052197135321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082F04AtanP4 : Rat := ((328629718600482536137702979391717709655061655669248108601698946287754444268961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082F04AtanP5 : Rat := ((7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082F04AtanP6 : Rat := ((188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082F04AtanH6_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 6 0 = q11EdgeS000G017082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082F04AtanH5_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 5 1 = q11EdgeS000G017082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23942897633706584841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH6)) = q11EdgeS000G017082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F04AtanDown ^ 2) 5 0 q11EdgeS000G017082F04AtanH6 q11EdgeS000G017082F04AtanH5 q11EdgeS000G017082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34d705bab3670782 : q11EdgeS000G017082F04AtanH4 = N3.frac (1208906229971110687500397) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanH4_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 4 2 = q11EdgeS000G017082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH4 = N3.frac (1208906229971110687500397) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34d705bab3670782
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-23942897633706584841 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-2176627057609689531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH5) = N3.frac (-2176627057609689531) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-2176627057609689531 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208906229971110687500397 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH5)) = N3.frac (1208906229971110687500397) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208906229971110687500397 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208906229971110687500397 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH5)) = q11EdgeS000G017082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F04AtanDown ^ 2) 4 1 q11EdgeS000G017082F04AtanH5 q11EdgeS000G017082F04AtanH4 q11EdgeS000G017082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd078243bdf3f51f : q11EdgeS000G017082F04AtanH3 = N3.frac (1461479124772370624961253615368184900968386790405) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanH3_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 3 3 = q11EdgeS000G017082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH3 = N3.frac (1461479124772370624961253615368184900968386790405) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd078243bdf3f51f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F04AtanH4 = N3.frac (1208906229971110687500397) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34d705bab3670782
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-23942897633706584841 : Int) * (1208906229971110687500397 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-3216079790327606061602478299731241077964653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH4) = N3.frac (-3216079790327606061602478299731241077964653) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-3216079790327606061602478299731241077964653 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461479124772370624961253615368184900968386790405 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH4)) = N3.frac (1461479124772370624961253615368184900968386790405) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461479124772370624961253615368184900968386790405 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461479124772370624961253615368184900968386790405 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH4)) = q11EdgeS000G017082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F04AtanDown ^ 2) 3 2 q11EdgeS000G017082F04AtanH4 q11EdgeS000G017082F04AtanH3 q11EdgeS000G017082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bac8639d25810ee3 : q11EdgeS000G017082F04AtanH2 = N3.frac (1766822070460471312466658082432516128024122555495921439771650708566012201) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanH2_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 2 4 = q11EdgeS000G017082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH2 = N3.frac (1766822070460471312466658082432516128024122555495921439771650708566012201) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bac8639d25810ee3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F04AtanH3 = N3.frac (1461479124772370624961253615368184900968386790405) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd078243bdf3f51f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-23942897633706584841 : Int) * (1461479124772370624961253615368184900968386790405 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-4998863582603423327883662080477560672268275939503669991098545321515 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH3) = N3.frac (-4998863582603423327883662080477560672268275939503669991098545321515) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-4998863582603423327883662080477560672268275939503669991098545321515 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1766822070460471312466658082432516128024122555495921439771650708566012201 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH3)) = N3.frac (1766822070460471312466658082432516128024122555495921439771650708566012201) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1766822070460471312466658082432516128024122555495921439771650708566012201 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1766822070460471312466658082432516128024122555495921439771650708566012201 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH3)) = q11EdgeS000G017082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F04AtanDown ^ 2) 2 3 q11EdgeS000G017082F04AtanH3 q11EdgeS000G017082F04AtanH2 q11EdgeS000G017082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11968a5561440ff7 : q11EdgeS000G017082F04AtanH1 = N3.frac (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanH1_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 1 5 = q11EdgeS000G017082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH1 = N3.frac (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11968a5561440ff7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F04AtanH2 = N3.frac (1766822070460471312466658082432516128024122555495921439771650708566012201) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bac8639d25810ee3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-23942897633706584841 : Int) * (1766822070460471312466658082432516128024122555495921439771650708566012201 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-42302839970008587499053954112398124202880033202435068861502207137297489243791673302047645041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH2) = N3.frac (-42302839970008587499053954112398124202880033202435068861502207137297489243791673302047645041) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-42302839970008587499053954112398124202880033202435068861502207137297489243791673302047645041 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH2)) = N3.frac (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH2)) = q11EdgeS000G017082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F04AtanDown ^ 2) 1 4 q11EdgeS000G017082F04AtanH2 q11EdgeS000G017082F04AtanH1 q11EdgeS000G017082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb3c19a3c294cbf1 : q11EdgeS000G017082F04AtanH0 = N3.frac (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanH0_exact : hsum (-q11EdgeS000G017082F04AtanDown ^ 2) 0 6 = q11EdgeS000G017082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge8 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (-23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F04AtanH0 = N3.frac (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb3c19a3c294cbf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F04AtanH1 = N3.frac (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11968a5561440ff7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-23942897633706584841 : Int) * (10679808271084640386212611368985423378640913971683656544528623532489686736435471375094904291747757 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-85235185394064149758280321368688066540104586532965307433185371479536595345788475360267701855193465605751329163983879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH1) = N3.frac (-85235185394064149758280321368688066540104586532965307433185371479536595345788475360267701855193465605751329163983879) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-85235185394064149758280321368688066540104586532965307433185371479536595345788475360267701855193465605751329163983879 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH1)) = N3.frac (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F04AtanDown ^ 2)) * q11EdgeS000G017082F04AtanH1)) = q11EdgeS000G017082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F04AtanDown ^ 2) 0 5 q11EdgeS000G017082F04AtanH1 q11EdgeS000G017082F04AtanH0 q11EdgeS000G017082F04AtanH1_exact hBridge33
theorem q11EdgeS000G017082F04AtanP0_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1e297c9d769d8a22 : q11EdgeS000G017082F04AtanP1 = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanP1_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP1 = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e297c9d769d8a22
  have hBridge2 : q11EdgeS000G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge10 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23942897633706584841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04AtanP0 * (q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23942897633706584841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23942897633706584841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F04AtanP0 * (q11EdgeS000G017082F04AtanDown ^ 2)) = q11EdgeS000G017082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04AtanDown ^ 2) 0 q11EdgeS000G017082F04AtanP0 q11EdgeS000G017082F04AtanP1 q11EdgeS000G017082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38b5916a0c375904 : q11EdgeS000G017082F04AtanP2 = N3.frac (573262347098152379723684424843530995281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanP2_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP2 = N3.frac (573262347098152379723684424843530995281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38b5916a0c375904
  have hBridge2 : q11EdgeS000G017082F04AtanP1 = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e297c9d769d8a22
  have hBridge3 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge10 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23942897633706584841 : Int) * (23942897633706584841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (573262347098152379723684424843530995281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04AtanP1 * (q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (573262347098152379723684424843530995281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573262347098152379723684424843530995281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (573262347098152379723684424843530995281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F04AtanP1 * (q11EdgeS000G017082F04AtanDown ^ 2)) = q11EdgeS000G017082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04AtanDown ^ 2) 1 q11EdgeS000G017082F04AtanP1 q11EdgeS000G017082F04AtanP2 q11EdgeS000G017082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_edc17a45e958170e : q11EdgeS000G017082F04AtanP3 = N3.frac (13725561693829435515535155820245975845537831868052197135321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanP3_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP3 = N3.frac (13725561693829435515535155820245975845537831868052197135321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edc17a45e958170e
  have hBridge2 : q11EdgeS000G017082F04AtanP2 = N3.frac (573262347098152379723684424843530995281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38b5916a0c375904
  have hBridge3 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge10 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573262347098152379723684424843530995281 : Int) * (23942897633706584841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13725561693829435515535155820245975845537831868052197135321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04AtanP2 * (q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (13725561693829435515535155820245975845537831868052197135321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13725561693829435515535155820245975845537831868052197135321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13725561693829435515535155820245975845537831868052197135321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F04AtanP2 * (q11EdgeS000G017082F04AtanDown ^ 2)) = q11EdgeS000G017082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04AtanDown ^ 2) 2 q11EdgeS000G017082F04AtanP2 q11EdgeS000G017082F04AtanP3 q11EdgeS000G017082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_077bc5544d03a243 : q11EdgeS000G017082F04AtanP4 = N3.frac (328629718600482536137702979391717709655061655669248108601698946287754444268961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanP4_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP4 = N3.frac (328629718600482536137702979391717709655061655669248108601698946287754444268961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_077bc5544d03a243
  have hBridge2 : q11EdgeS000G017082F04AtanP3 = N3.frac (13725561693829435515535155820245975845537831868052197135321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edc17a45e958170e
  have hBridge3 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge10 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13725561693829435515535155820245975845537831868052197135321 : Int) * (23942897633706584841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (328629718600482536137702979391717709655061655669248108601698946287754444268961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04AtanP3 * (q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (328629718600482536137702979391717709655061655669248108601698946287754444268961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328629718600482536137702979391717709655061655669248108601698946287754444268961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (328629718600482536137702979391717709655061655669248108601698946287754444268961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F04AtanP3 * (q11EdgeS000G017082F04AtanDown ^ 2)) = q11EdgeS000G017082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04AtanDown ^ 2) 3 q11EdgeS000G017082F04AtanP3 q11EdgeS000G017082F04AtanP4 q11EdgeS000G017082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f49f116728dac1b : q11EdgeS000G017082F04AtanP5 = N3.frac (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanP5_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP5 = N3.frac (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f49f116728dac1b
  have hBridge2 : q11EdgeS000G017082F04AtanP4 = N3.frac (328629718600482536137702979391717709655061655669248108601698946287754444268961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_077bc5544d03a243
  have hBridge3 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge10 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328629718600482536137702979391717709655061655669248108601698946287754444268961 : Int) * (23942897633706584841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04AtanP4 * (q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F04AtanP4 * (q11EdgeS000G017082F04AtanDown ^ 2)) = q11EdgeS000G017082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04AtanDown ^ 2) 4 q11EdgeS000G017082F04AtanP4 q11EdgeS000G017082F04AtanP5 q11EdgeS000G017082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf9a9b5093b058d4 : q11EdgeS000G017082F04AtanP6 = N3.frac (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanP6_exact : (q11EdgeS000G017082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G017082F04AtanP6 = N3.frac (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf9a9b5093b058d4
  have hBridge2 : q11EdgeS000G017082F04AtanP5 = N3.frac (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f49f116728dac1b
  have hBridge3 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4893148029 : Int) * (4893148029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23942897633706584841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F04AtanDown ^ 2) = (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanDown) := pow_two q11EdgeS000G017082F04AtanDown
  have hBridge10 : (q11EdgeS000G017082F04AtanDown ^ 2) = N3.frac (23942897633706584841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7868347711845154164614442322655141344103080096585807475145597064257552202865137256520140169420201 : Int) * (23942897633706584841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F04AtanP5 * (q11EdgeS000G017082F04AtanDown ^ 2)) = N3.frac (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F04AtanP5 * (q11EdgeS000G017082F04AtanDown ^ 2)) = q11EdgeS000G017082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F04AtanDown ^ 2) 5 q11EdgeS000G017082F04AtanP5 q11EdgeS000G017082F04AtanP6 q11EdgeS000G017082F04AtanP5_exact hBridge19
def q11EdgeS000G017082F04AtanSeries : QI := ⟨((992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Rat) / (65 * 2 ^ 520)), ((992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS000G017082F04AtanShifted : QI := ⟨((992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Rat) / (65 * 2 ^ 520)), ((992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS000G017082F04AtanPositive : QI := ⟨((6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499 : Rat) / (1239776611328125 * 2 ^ 520)), ((6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693 : Rat) / (1239776611328125 * 2 ^ 520))⟩
def q11EdgeS000G017082F04AtanValue : QI := ⟨((1722215710451 : Rat) / 1099511627776), ((1722215710453 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_076fd6e9d3c88c4b : q11EdgeS000G017082F04AtanSeries.lo = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9cedbae8cc74cd6b : q11EdgeS000G017082F04AtanSeries.hi = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanSeries_exact : atser q11EdgeS000G017082F04AtanRatio = q11EdgeS000G017082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082F04AtanRatio q11EdgeS000G017082F04AtanDown q11EdgeS000G017082F04AtanUp q11EdgeS000G017082F04AtanH0 q11EdgeS000G017082F04AtanP6 q11EdgeS000G017082F04AtanSeries
    q11EdgeS000G017082F04AtanDown_exact q11EdgeS000G017082F04AtanUp_exact q11EdgeS000G017082F04AtanH0_exact q11EdgeS000G017082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04AtanDown = N3.frac (4893148029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082F04AtanUp = N3.frac (2446574015) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082F04AtanH0 = N3.frac (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb3c19a3c294cbf1
  have hBridge7 : q11EdgeS000G017082F04AtanP6 = N3.frac (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf9a9b5093b058d4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4893148029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4893148029 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (4893148029 : Int) * (12911164155249148884129837579693690683581988859559584598845863597331758573488860184672866498698833963713910108534573483001 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (63176237438352822866307464133168312992104871448053939187901393136086744122970867866088612717888330474144976767459124316702008155029 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanH0) = N3.frac (63176237438352822866307464133168312992104871448053939187901393136086744122970867866088612717888330474144976767459124316702008155029) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4893148029 : Int) * (188391043811117962927374045516739389517863028697009342315713569697866258693852119943666840632080608960191718785773041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) = N3.frac (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) / (13 : Rat)) = N3.frac (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((63176237438352822866307464133168312992104871448053939187901393136086744122970867866088612717888330474144976767459124316702008155029 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanH0) - ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) / (13 : Rat))) = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((63176237438352822866307464133168312992104871448053939187901393136086744122970867866088612717888330474144976767459124316702008155029 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (921825264705624508584575380965989630325994739160741701546720149295668409233426615119824992271522345902681848238727628810486189 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (992880000129278391941055604729646746316639789900088073275739415052021400432871970748670770966532307356605692655966998478702021397009970809151879994165299297 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanH0) + ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) / (13 : Rat))) = N3.frac (992880000129278391941055604729646746316639789900088073275739415052021400432871970748670770966532307356605692655966998478702021397009970809151879994165299297) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2446574015 : Int) * 1099511627776 - (4893148029 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082F04AtanUp - q11EdgeS000G017082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((992880000129278391941055604729646746316639789900088073275739415052021400432871970748670770966532307356605692655966998478702021397009970809151879994165299297 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 520 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * ((65 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanH0) + ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F04AtanUp - q11EdgeS000G017082F04AtanDown)) = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082F04AtanSeries.lo = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_076fd6e9d3c88c4b
  have hBridge52 : q11EdgeS000G017082F04AtanSeries.hi = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cedbae8cc74cd6b
  have hInt53 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanH0) - ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) / (13 : Rat))) = q11EdgeS000G017082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanH0) + ((q11EdgeS000G017082F04AtanDown * q11EdgeS000G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F04AtanUp - q11EdgeS000G017082F04AtanDown)) = q11EdgeS000G017082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e2d2b12eba354f5 : q11EdgeS000G017082F04AtanShifted.lo = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f62214e0dc158ff : q11EdgeS000G017082F04AtanShifted.hi = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanShifted_exact : atanS q11EdgeS000G017082F04AtanReduced = q11EdgeS000G017082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082F04AtanReduced q11EdgeS000G017082F04AtanRatio q11EdgeS000G017082F04AtanIndex q11EdgeS000G017082F04AtanSeries q11EdgeS000G017082F04AtanShifted
    q11EdgeS000G017082F04AtanIndex_exact q11EdgeS000G017082F04AtanRatio_exact q11EdgeS000G017082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04AtanSeries.lo = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_076fd6e9d3c88c4b
  have hBridge5 : q11EdgeS000G017082F04AtanSeries.hi = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cedbae8cc74cd6b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt8 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt9 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082F04AtanSeries.lo) = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt13 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt14 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082F04AtanSeries.hi) = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082F04AtanShifted.lo = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e2d2b12eba354f5
  have hBridge17 : q11EdgeS000G017082F04AtanShifted.hi = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f62214e0dc158ff
  have hInt18 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt19 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt20 : (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082F04AtanSeries.lo) = q11EdgeS000G017082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt23 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt24 : (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082F04AtanSeries.hi) = q11EdgeS000G017082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b9aa4a51ece0a3ae : q11EdgeS000G017082F04AtanPositive.lo = N3.frac (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_390c7882fa95591f : q11EdgeS000G017082F04AtanPositive.hi = N3.frac (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F04AtanPositive_exact : atanP q11EdgeS000G017082F04AtanMagnitude = q11EdgeS000G017082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082F04AtanMagnitude q11EdgeS000G017082F04AtanReduced q11EdgeS000G017082F04AtanShifted q11EdgeS000G017082F04AtanPositive
    q11EdgeS000G017082F04AtanReduced_exact q11EdgeS000G017082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04AtanMagnitude = N3.frac (8633979687150949859989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (8633979687150949859989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8595555954625949859988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082F04AtanShifted.lo = N3.frac (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e2d2b12eba354f5
  have hBridge24 : q11EdgeS000G017082F04AtanShifted.hi = N3.frac (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f62214e0dc158ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (992880000332192047711595099769450566253195599773746952548962539857866602808521133771955536274352204055732670781355749001593451885214089228305618539074160737 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499 : Int) * 100000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F04AtanShifted.hi) = N3.frac (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt42 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (992880000129278391941055604720428493669583544814242319466079518748761453041264553733203569473575623264271426504768748555986797937983152326764603706060437407 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693 : Int) * 200000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F04AtanShifted.lo) = N3.frac (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082F04AtanPositive.lo = N3.frac (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9aa4a51ece0a3ae
  have hBridge46 : q11EdgeS000G017082F04AtanPositive.hi = N3.frac (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_390c7882fa95591f
  have hInt47 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F04AtanShifted.hi) = q11EdgeS000G017082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F04AtanShifted.lo) = q11EdgeS000G017082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082F04AtanValue_exact : atanI q11EdgeS000G017082F04AtanArgument = q11EdgeS000G017082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082F04AtanArgument q11EdgeS000G017082F04AtanMagnitude q11EdgeS000G017082F04AtanPositive q11EdgeS000G017082F04AtanValue
    q11EdgeS000G017082F04AtanMagnitude_exact q11EdgeS000G017082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04AtanArgument = N3.frac (8633979687150949859989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (8633979687150949859989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633979687150949859989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F04AtanPositive.lo = N3.frac (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9aa4a51ece0a3ae
  have hBridge10 : q11EdgeS000G017082F04AtanPositive.hi = N3.frac (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_390c7882fa95591f
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1722215710451 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) ≤ (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2260079996002498334606916251658048876007350463706846025092922461455754374740932878932969136252503389442919653048266870579416988562679603133045897626524711803914500360372224 rfl
  have hInt13 : (6665441242850820566135236404748827211270432929727673539813179615279720920021020579789541520164551527601693819553099147284286213778282128451039826320601487904537565111062499 : Int) * 1099511627776 < ((1722215710451 : Int)+1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1995327794262486096410230354217830021874284196149138201235356317069219560585144042415281983771172014853233036317561221732565444946971407836281188239664088196085499639627775 rfl
  have hBridge14 : (rdn q11EdgeS000G017082F04AtanPositive.lo) = N3.frac (1722215710451) 1099511627776 := root129_rdn_cert (1722215710451 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1722215710453 : Int)-1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) < (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2260080019396850066424858212025642100917172072763629748784631005501726130410699023878277021487584866458329232447076368949175747543116999043133129232741790744413352407072767 rfl
  have hInt17 : (6665441242854690836995642691271124997053593538683251982022216752452084054000700772587324470262644478217793695687667807364803359021895306252793315583811168041209456888049693 : Int) * 1099511627776 ≤ (1722215710453 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1995327770868134364592288393850236796964462587092354477543647773023247804915377897469974098536090537837823456918751723362806685966534011926193956633447009255586647592927232 rfl
  have hBridge18 : (rup q11EdgeS000G017082F04AtanPositive.hi) = N3.frac (1722215710453) 1099511627776 := root129_rup_cert (1722215710453 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082F04AtanValue.lo = N3.frac (1722215710451) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082F04AtanValue.hi = N3.frac (1722215710453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722215710451 : Int) * 1099511627776 = (1722215710451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082F04AtanPositive.lo) = q11EdgeS000G017082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722215710453 : Int) * 1099511627776 = (1722215710453 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082F04AtanPositive.hi) = q11EdgeS000G017082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082F04 : EV := ⟨⟨((891591235631 : Rat) / 137438953472), ((3566364942635 : Rat) / 549755813888)⟩, ⟨((1062343588933 : Rat) / 549755813888), ((1062343588949 : Rat) / 549755813888)⟩, ⟨((1722215710451 : Rat) / 1099511627776), ((1722215710453 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082F04AtU_exact : edge q11EdgeS000G017082F04U q11EdgeS000G017082Y = q11EdgeS000G017082F04 := by
  refine q11Edge082_exact q11EdgeS000G017082F04U q11EdgeS000G017082Y q11EdgeS000G017082F04LogArgument q11EdgeS000G017082F04AtanArgument q11EdgeS000G017082F04LogValue q11EdgeS000G017082F04AtanValue q11EdgeS000G017082F04
    q11EdgeS000G017082F04LogArgument_exact q11EdgeS000G017082F04AtanArgument_exact q11EdgeS000G017082F04LogValue_exact q11EdgeS000G017082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F04U = N3.frac (8633979687150949859989) (1250225225792208805000) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (1250225225792208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250225225792208804999 rfl
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (8633979687150949859989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633979687150949859989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082F04LogValue.lo = N3.frac (1062343588933) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G017082F04LogValue.hi = N3.frac (1062343588949) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1062343588933 : Int) * (549755813888 : Int) = (1062343588933 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) = N3.frac (1062343588933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1062343588949 : Int) * (549755813888 : Int) = (1062343588949 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) = N3.frac (1062343588949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082F04AtanValue.lo = N3.frac (1722215710451) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082F04AtanValue.hi = N3.frac (1722215710453) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1062343588933 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512587775045 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) - (1 : Rat)) = N3.frac (512587775045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137463717309740864232402976768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8633979687150949859989 : Int) * (512587775045 : Int) * (137463717309740864232402976768000 : Int) = (885134487524086112758023155634901 : Int) * 1250225225792208805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) - (1 : Rat))) = N3.frac (885134487524086112758023155634901) (137463717309740864232402976768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1722215710451 : Int) * (4295741165929402007262593024 : Int) = (206793611902256472246171875 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.lo) = N3.frac (206793611902256472246171875) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137463717309740864232402976768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137463717309740864232402976768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((885134487524086112758023155634901 : Int) * 4295741165929402007262593024 + (206793611902256472246171875 : Int) * 137463717309740864232402976768000) * (137463717309740864232402976768000 : Int) = (891751883104958319869900655634901 : Int) * 137463717309740864232402976768000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.lo)) = N3.frac (891751883104958319869900655634901) (137463717309740864232402976768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1062343588949 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512587775061 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) - (1 : Rat)) = N3.frac (512587775061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8633979687150949859989 : Int) * (512587775061 : Int) * (687318586548704321162014883840000 : Int) = (4425672437758574238784530975934329 : Int) * 1250225225792208805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) - (1 : Rat))) = N3.frac (4425672437758574238784530975934329) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1722215710453 : Int) * (4295741165929402007262593024 : Int) = (206793611902496620574453125 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.hi) = N3.frac (206793611902496620574453125) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4425672437758574238784530975934329 : Int) * 4295741165929402007262593024 + (206793611902496620574453125 : Int) * 687318586548704321162014883840000) * (687318586548704321162014883840000 : Int) = (4458759415662973698076443475934329 : Int) * 687318586548704321162014883840000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.hi)) = N3.frac (4458759415662973698076443475934329) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137463717309740864232402976768000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7132729885048 : Int) * 137463717309740864232402976768000 ≤ (891751883104958319869900655634901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67272989732695185309970701746176 rfl
  have hInt80 : (891751883104958319869900655634901 : Int) * 1099511627776 < ((7132729885048 : Int)+1) * 137463717309740864232402976768000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70190727577045678922432275021823 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.lo))) = N3.frac (7132729885048) 1099511627776 := root129_rdn_cert (7132729885048 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687318586548704321162014883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7132729885270 : Int)-1) * 687318586548704321162014883840000 < (4458759415662973698076443475934329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371781622161775132455999115362303 rfl
  have hInt84 : (4458759415662973698076443475934329 : Int) * 1099511627776 ≤ (7132729885270 : Int) * 687318586548704321162014883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315536964386929188706015768477696 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.hi))) = N3.frac (7132729885270) 1099511627776 := root129_rup_cert (7132729885270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082F04.g.lo = N3.frac (891591235631) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7132729885048 : Int) * 137438953472 = (891591235631 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.lo))) = q11EdgeS000G017082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082F04.g.hi = N3.frac (3566364942635) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7132729885270 : Int) * 549755813888 = (3566364942635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F04AtanValue.hi))) = q11EdgeS000G017082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082F04.l.lo = N3.frac (1062343588933) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1062343588933 : Int) * 549755813888 = (1062343588933 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.lo) = q11EdgeS000G017082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082F04.l.hi = N3.frac (1062343588949) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1062343588949 : Int) * 549755813888 = (1062343588949 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F04LogValue.hi) = q11EdgeS000G017082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082F04.a.lo = N3.frac (1722215710451) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722215710451 : Int) * 1099511627776 = (1722215710451 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082F04AtanValue.lo = q11EdgeS000G017082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082F04.a.hi = N3.frac (1722215710453) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722215710453 : Int) * 1099511627776 = (1722215710453 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082F04AtanValue.hi = q11EdgeS000G017082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082F04_exact : edge (q11EdgeS000G017082X + frequencyEdge 4) q11EdgeS000G017082Y = q11EdgeS000G017082F04 := by
  rw [q11EdgeS000G017082F04U_exact]
  exact q11EdgeS000G017082F04AtU_exact

end Li2Lean.P0.Q11Data
end
