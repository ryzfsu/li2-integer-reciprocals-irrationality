/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082F01U : Rat := ((195370059980856233629 : Rat) / 50037086961665605000)
def q11EdgeS000G035082F01LogArgument : Rat := ((38179184723706892390334979270867430509641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082F01AtanArgument : Rat := ((195370059980856233629 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082F01U_exact : q11EdgeS000G035082X + frequencyEdge 1 = q11EdgeS000G035082F01U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 2 + (3 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (195370059980856233629 : Int) * 50037086961665605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G035082X + frequencyEdge 1) = N3.frac (195370059980856233629) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082F01U = N3.frac (195370059980856233629) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (195370059980856233629 : Int) * 50037086961665605000 = (195370059980856233629 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X + frequencyEdge 1) = q11EdgeS000G035082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082F01LogArgument_exact : q11EdgeS000G035082F01U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082F01LogArgument := by
  have hBridge1 : q11EdgeS000G035082F01U = N3.frac (195370059980856233629) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (195370059980856233629 : Int) * (195370059980856233629 : Int) * (2503710071609286086054795840016025000000 : Int) = (38169460336923362431309979270867430509641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082F01U * q11EdgeS000G035082F01U) = N3.frac (38169460336923362431309979270867430509641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01U ^ 2) = (q11EdgeS000G035082F01U * q11EdgeS000G035082F01U) := pow_two q11EdgeS000G035082F01U
  have hBridge8 : (q11EdgeS000G035082F01U ^ 2) = N3.frac (38169460336923362431309979270867430509641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38169460336923362431309979270867430509641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (38179184723706892390334979270867430509641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082F01U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (38179184723706892390334979270867430509641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082F01LogArgument = N3.frac (38179184723706892390334979270867430509641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38179184723706892390334979270867430509641 : Int) * 2503710071609286086054795840016025000000 = (38179184723706892390334979270867430509641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082F01U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082F01AtanArgument_exact : q11EdgeS000G035082F01U / q11EdgeS000G035082Y = q11EdgeS000G035082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G035082F01U = N3.frac (195370059980856233629) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (195370059980856233629 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (195370059980856233629 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082F01U / q11EdgeS000G035082Y) = N3.frac (195370059980856233629) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082F01AtanArgument = N3.frac (195370059980856233629) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195370059980856233629 : Int) * 3118394905000000000 = (195370059980856233629 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082F01U / q11EdgeS000G035082Y) = q11EdgeS000G035082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082F01LogK : Int := 4
def q11EdgeS000G035082F01LogDown : Rat := ((1047906315579 : Rat) / 1099511627776)
def q11EdgeS000G035082F01LogUp : Rat := ((261976578895 : Rat) / 274877906944)
def q11EdgeS000G035082F01LogY : Rat := ((-51605312197 : Rat) / 2147417943355)
theorem q11EdgeS000G035082F01LogK_exact : logRed q11EdgeS000G035082F01LogArgument = q11EdgeS000G035082F01LogK := by
  have hBridge1 : q11EdgeS000G035082F01LogArgument = N3.frac (38179184723706892390334979270867430509641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (917343968655648656474559602430355835961 : Int) * 38179184723706892390334979270867430509641 + (-13988618423366690581644526542449336084033 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082F01LogArgument.num = (38179184723706892390334979270867430509641 : Int) ∧ q11EdgeS000G035082F01LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (917343968655648656474559602430355835961) (-13988618423366690581644526542449336084033) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38179184723706892390334979270867430509641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38179184723706892390334979270867430509641 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38179184723706892390334979270867430509641 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40059361145748577376876733440256400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38179184723706892390334979270867430509641 : Int) * 1 * (40059361145748577376876733440256400000000 : Int) = (38179184723706892390334979270867430509641 : Int) * 2503710071609286086054795840016025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082F01LogArgument / pow2z (4 : Int)) = N3.frac (38179184723706892390334979270867430509641) (40059361145748577376876733440256400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40059361145748577376876733440256400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40059361145748577376876733440256399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (38179184723706892390334979270867430509641 : Int) * 3 ≤ (4 : Int) * 40059361145748577376876733440256400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45699890411873632336501995948423308471077 rfl
  have hBridge42 : (q11EdgeS000G035082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40059361145748577376876733440256400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40059361145748577376876733440256399999999 rfl
  have hInt45 : (2 : Int) * 40059361145748577376876733440256400000000 ≤ (38179184723706892390334979270867430509641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34418831879623522417251470932089491528923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 130 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G035082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38179184723706892390334979270867430509641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G035082F01LogDown_exact : rdn (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK) = q11EdgeS000G035082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogArgument = N3.frac (38179184723706892390334979270867430509641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40059361145748577376876733440256400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38179184723706892390334979270867430509641 : Int) * 1 * (40059361145748577376876733440256400000000 : Int) = (38179184723706892390334979270867430509641 : Int) * 2503710071609286086054795840016025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK) = N3.frac (38179184723706892390334979270867430509641) (40059361145748577376876733440256400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40059361145748577376876733440256400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047906315579 : Int) * 40059361145748577376876733440256400000000 ≤ (38179184723706892390334979270867430509641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33618329923990378194680694083485571388416 rfl
  have hInt18 : (38179184723706892390334979270867430509641 : Int) * 1099511627776 < ((1047906315579 : Int)+1) * 40059361145748577376876733440256400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6441031221758199182196039356770828611583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK)) = N3.frac (1047906315579) 1099511627776 := root129_rdn_cert (1047906315579 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F01LogDown = N3.frac (1047906315579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047906315579 : Int) * 1099511627776 = (1047906315579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK)) = q11EdgeS000G035082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F01LogUp_exact : rup (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK) = q11EdgeS000G035082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogArgument = N3.frac (38179184723706892390334979270867430509641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40059361145748577376876733440256400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38179184723706892390334979270867430509641 : Int) * 1 * (40059361145748577376876733440256400000000 : Int) = (38179184723706892390334979270867430509641 : Int) * 2503710071609286086054795840016025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK) = N3.frac (38179184723706892390334979270867430509641) (40059361145748577376876733440256400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40059361145748577376876733440256400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047906315580 : Int)-1) * 40059361145748577376876733440256400000000 < (38179184723706892390334979270867430509641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33618329923990378194680694083485571388415 rfl
  have hInt18 : (38179184723706892390334979270867430509641 : Int) * 1099511627776 ≤ (1047906315580 : Int) * 40059361145748577376876733440256400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6441031221758199182196039356770828611584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK)) = N3.frac (1047906315580) 1099511627776 := root129_rup_cert (1047906315580 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F01LogUp = N3.frac (261976578895) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047906315580 : Int) * 274877906944 = (261976578895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082F01LogArgument / pow2z q11EdgeS000G035082F01LogK)) = q11EdgeS000G035082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F01LogY_exact : logCoordinate q11EdgeS000G035082F01LogDown = q11EdgeS000G035082F01LogY := by
  have hBridge1 : q11EdgeS000G035082F01LogDown = N3.frac (1047906315579) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1047906315579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51605312197 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082F01LogDown - (1 : Rat)) = N3.frac (-51605312197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1047906315579 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147417943355 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082F01LogDown + (1 : Rat)) = N3.frac (2147417943355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51605312197 : Int) * 1099511627776 * (2147417943355 : Int) = (-51605312197 : Int) * 1099511627776 * (2147417943355 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082F01LogDown - (1 : Rat)) / (q11EdgeS000G035082F01LogDown + (1 : Rat))) = N3.frac (-51605312197) (2147417943355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082F01LogDown = ((q11EdgeS000G035082F01LogDown - (1 : Rat)) / (q11EdgeS000G035082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082F01LogDown = N3.frac (-51605312197) (2147417943355) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt23 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51605312197 : Int) * 2147417943355 = (-51605312197 : Int) * 2147417943355 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082F01LogDown = q11EdgeS000G035082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082F01LogH0 : Rat := ((1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012 : Rat) / 1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125)
def q11EdgeS000G035082F01LogH1 : Rat := ((104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943 : Rat) / 313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125)
def q11EdgeS000G035082F01LogH2 : Rat := ((13596962123380708039363930553751920712495579946663823970814571210983101347552 : Rat) / 67956765616560616049712201877339830190009478723915193103272861231611500828125)
def q11EdgeS000G035082F01LogH3 : Rat := ((2106185535270313808014859538926999347975283374053503 : Rat) / 14736676339445365320445995345562306067640937778833125)
def q11EdgeS000G035082F01LogH4 : Rat := ((50749410032095746407917556 : Rat) / 456528978520858780876946475)
def q11EdgeS000G035082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F01LogP1 : Rat := ((2663108246949836966809 : Rat) / 4611403823443017988656025)
def q11EdgeS000G035082F01LogP2 : Rat := ((7092145534972233834231542677544921367642481 : Rat) / 21265045222864885022288593572239979895585768800625)
def q11EdgeS000G035082F01LogP3 : Rat := ((18887151262753019308088237595012371739822391197682272112175413129 : Rat) / 98061710846407815367550074859076234040417718216327839975862714619930015625)
def q11EdgeS000G035082F01LogP4 : Rat := ((50298528289226592847843102073385799130115448694167525121538129756236625938995835835361 : Rat) / 452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625)
def q11EdgeS000G035082F01LogP5 : Rat := ((133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049 : Rat) / 2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625)
def q11EdgeS000G035082F01LogP6 : Rat := ((356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641 : Rat) / 9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625)
theorem q11EdgeS000G035082F01LogH6_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 6 0 = q11EdgeS000G035082F01LogH6 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082F01LogH5_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 5 1 = q11EdgeS000G035082F01LogH5 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2663108246949836966809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611403823443017988656025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH6)) = q11EdgeS000G035082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 5 0 q11EdgeS000G035082F01LogH6 q11EdgeS000G035082F01LogH5 q11EdgeS000G035082F01LogH6_exact hBridge32
theorem q11EdgeS000G035082F01LogH4_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 4 2 = q11EdgeS000G035082F01LogH4 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH4 = N3.frac (50749410032095746407917556) (456528978520858780876946475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50725442057873197875216275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2663108246949836966809 : Int) * (1 : Int) * (50725442057873197875216275 : Int) = (2663108246949836966809 : Int) * 4611403823443017988656025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH5) = N3.frac (2663108246949836966809) (50725442057873197875216275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50725442057873197875216275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456528978520858780876946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50725442057873197875216275 + (2663108246949836966809 : Int) * 9) * (456528978520858780876946475 : Int) = (50749410032095746407917556 : Int) * 9 * 50725442057873197875216275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH5)) = N3.frac (50749410032095746407917556) (456528978520858780876946475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456528978520858780876946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456528978520858780876946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50749410032095746407917556 : Int) * 456528978520858780876946475 = (50749410032095746407917556 : Int) * 456528978520858780876946475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH5)) = q11EdgeS000G035082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 4 1 q11EdgeS000G035082F01LogH5 q11EdgeS000G035082F01LogH4 q11EdgeS000G035082F01LogH5_exact hBridge32
theorem q11EdgeS000G035082F01LogH3_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 3 3 = q11EdgeS000G035082F01LogH3 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH3 = N3.frac (2106185535270313808014859538926999347975283374053503) (14736676339445365320445995345562306067640937778833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F01LogH4 = N3.frac (50749410032095746407917556) (456528978520858780876946475) := rfl
  have hInt19 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456528978520858780876946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2105239477063623617206570763651758009662991111261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2663108246949836966809 : Int) * (50749410032095746407917556 : Int) * (2105239477063623617206570763651758009662991111261875 : Int) = (135151172384312972612682182177334044613180398804 : Int) * 4611403823443017988656025 * 456528978520858780876946475 := rfl
  have hBridge23 : ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH4) = N3.frac (135151172384312972612682182177334044613180398804) (2105239477063623617206570763651758009662991111261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2105239477063623617206570763651758009662991111261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14736676339445365320445995345562306067640937778833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2105239477063623617206570763651758009662991111261875 + (135151172384312972612682182177334044613180398804 : Int) * 7) * (14736676339445365320445995345562306067640937778833125 : Int) = (2106185535270313808014859538926999347975283374053503 : Int) * 7 * 2105239477063623617206570763651758009662991111261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH4)) = N3.frac (2106185535270313808014859538926999347975283374053503) (14736676339445365320445995345562306067640937778833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14736676339445365320445995345562306067640937778833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14736676339445365320445995345562306067640937778833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2106185535270313808014859538926999347975283374053503 : Int) * 14736676339445365320445995345562306067640937778833125 = (2106185535270313808014859538926999347975283374053503 : Int) * 14736676339445365320445995345562306067640937778833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH4)) = q11EdgeS000G035082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 3 2 q11EdgeS000G035082F01LogH4 q11EdgeS000G035082F01LogH3 q11EdgeS000G035082F01LogH4_exact hBridge32
theorem q11EdgeS000G035082F01LogH2_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 2 4 = q11EdgeS000G035082F01LogH2 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH2 = N3.frac (13596962123380708039363930553751920712495579946663823970814571210983101347552) (67956765616560616049712201877339830190009478723915193103272861231611500828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F01LogH3 = N3.frac (2106185535270313808014859538926999347975283374053503) (14736676339445365320445995345562306067640937778833125) := rfl
  have hInt19 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14736676339445365320445995345562306067640937778833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2663108246949836966809 : Int) * (2106185535270313808014859538926999347975283374053503 : Int) * (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) = (5609000068584829421490178283954674493684201880785350159998964660801181927 : Int) * 4611403823443017988656025 * 14736676339445365320445995345562306067640937778833125 := rfl
  have hBridge23 : ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH3) = N3.frac (5609000068584829421490178283954674493684201880785350159998964660801181927) (67956765616560616049712201877339830190009478723915193103272861231611500828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67956765616560616049712201877339830190009478723915193103272861231611500828125 + (5609000068584829421490178283954674493684201880785350159998964660801181927 : Int) * 5) * (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) = (13596962123380708039363930553751920712495579946663823970814571210983101347552 : Int) * 5 * 67956765616560616049712201877339830190009478723915193103272861231611500828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH3)) = N3.frac (13596962123380708039363930553751920712495579946663823970814571210983101347552) (67956765616560616049712201877339830190009478723915193103272861231611500828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13596962123380708039363930553751920712495579946663823970814571210983101347552 : Int) * 67956765616560616049712201877339830190009478723915193103272861231611500828125 = (13596962123380708039363930553751920712495579946663823970814571210983101347552 : Int) * 67956765616560616049712201877339830190009478723915193103272861231611500828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH3)) = q11EdgeS000G035082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 2 3 q11EdgeS000G035082F01LogH3 q11EdgeS000G035082F01LogH2 q11EdgeS000G035082F01LogH3_exact hBridge32
theorem q11EdgeS000G035082F01LogH1_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 1 5 = q11EdgeS000G035082F01LogH1 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH1 = N3.frac (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943) (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F01LogH2 = N3.frac (13596962123380708039363930553751920712495579946663823970814571210983101347552) (67956765616560616049712201877339830190009478723915193103272861231611500828125) := rfl
  have hInt19 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67956765616560616049712201877339830190009478723915193103272861231611500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2663108246949836966809 : Int) * (13596962123380708039363930553751920712495579946663823970814571210983101347552 : Int) * (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) = (36210181964239730238037367797524323458641018298727333607927280488170921425339566084706632197401568 : Int) * 4611403823443017988656025 * 67956765616560616049712201877339830190009478723915193103272861231611500828125 := rfl
  have hBridge23 : ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH2) = N3.frac (36210181964239730238037367797524323458641018298727333607927280488170921425339566084706632197401568) (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 + (36210181964239730238037367797524323458641018298727333607927280488170921425339566084706632197401568 : Int) * 3) * (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) = (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943 : Int) * 3 * 313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH2)) = N3.frac (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943) (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943 : Int) * 313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 = (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943 : Int) * 313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH2)) = q11EdgeS000G035082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 1 4 q11EdgeS000G035082F01LogH2 q11EdgeS000G035082F01LogH1 q11EdgeS000G035082F01LogH2_exact hBridge32
theorem q11EdgeS000G035082F01LogH0_exact : hsum (q11EdgeS000G035082F01LogY ^ 2) 0 6 = q11EdgeS000G035082F01LogH0 := by
  have hBridge1 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt2 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge6 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge8 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F01LogH0 = N3.frac (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012) (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F01LogH1 = N3.frac (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943) (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125) := rfl
  have hInt19 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2663108246949836966809 : Int) * (104494906446307121924203239552097809592505937082739128023546057516055386629088539168044442013287635943 : Int) * (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) = (278281247121412177630823612138844771984556664045238419682348315363103895928004137376732366391735269991661299376161366415887 : Int) * 4611403823443017988656025 * 313376088793028646581895606552900855807141888193321202069814390706701647122989598805879206143270703125 := rfl
  have hBridge23 : ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH1) = N3.frac (278281247121412177630823612138844771984556664045238419682348315363103895928004137376732366391735269991661299376161366415887) (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 + (278281247121412177630823612138844771984556664045238419682348315363103895928004137376732366391735269991661299376161366415887 : Int) * 1) * (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) = (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012 : Int) * 1 * 1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH1)) = N3.frac (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012) (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012 : Int) * 1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 = (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012 : Int) * 1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F01LogY ^ 2) * q11EdgeS000G035082F01LogH1)) = q11EdgeS000G035082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 0 5 q11EdgeS000G035082F01LogH1 q11EdgeS000G035082F01LogH0 q11EdgeS000G035082F01LogH1_exact hBridge32
theorem q11EdgeS000G035082F01LogP0_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F01LogP0 := by
  have hBridge1 : q11EdgeS000G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082F01LogP1_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F01LogP1 := by
  have hBridge1 : q11EdgeS000G035082F01LogP1 = N3.frac (2663108246949836966809) (4611403823443017988656025) := rfl
  have hBridge2 : q11EdgeS000G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt4 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge8 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge10 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2663108246949836966809 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 1 * 4611403823443017988656025 := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogP0 * (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2663108246949836966809 : Int) * 4611403823443017988656025 = (2663108246949836966809 : Int) * 4611403823443017988656025 := rfl
  have hBridge19 : (q11EdgeS000G035082F01LogP0 * (q11EdgeS000G035082F01LogY ^ 2)) = q11EdgeS000G035082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 0 q11EdgeS000G035082F01LogP0 q11EdgeS000G035082F01LogP1 q11EdgeS000G035082F01LogP0_exact hBridge19
theorem q11EdgeS000G035082F01LogP2_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F01LogP2 := by
  have hBridge1 : q11EdgeS000G035082F01LogP2 = N3.frac (7092145534972233834231542677544921367642481) (21265045222864885022288593572239979895585768800625) := rfl
  have hBridge2 : q11EdgeS000G035082F01LogP1 = N3.frac (2663108246949836966809) (4611403823443017988656025) := rfl
  have hBridge3 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt4 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge8 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge10 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge9.trans hBridge8
  have hInt11 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21265045222864885022288593572239979895585768800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2663108246949836966809 : Int) * (2663108246949836966809 : Int) * (21265045222864885022288593572239979895585768800625 : Int) = (7092145534972233834231542677544921367642481 : Int) * 4611403823443017988656025 * 4611403823443017988656025 := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogP1 * (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (7092145534972233834231542677544921367642481) (21265045222864885022288593572239979895585768800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21265045222864885022288593572239979895585768800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21265045222864885022288593572239979895585768800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7092145534972233834231542677544921367642481 : Int) * 21265045222864885022288593572239979895585768800625 = (7092145534972233834231542677544921367642481 : Int) * 21265045222864885022288593572239979895585768800625 := rfl
  have hBridge19 : (q11EdgeS000G035082F01LogP1 * (q11EdgeS000G035082F01LogY ^ 2)) = q11EdgeS000G035082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 1 q11EdgeS000G035082F01LogP1 q11EdgeS000G035082F01LogP2 q11EdgeS000G035082F01LogP1_exact hBridge19
theorem q11EdgeS000G035082F01LogP3_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F01LogP3 := by
  have hBridge1 : q11EdgeS000G035082F01LogP3 = N3.frac (18887151262753019308088237595012371739822391197682272112175413129) (98061710846407815367550074859076234040417718216327839975862714619930015625) := rfl
  have hBridge2 : q11EdgeS000G035082F01LogP2 = N3.frac (7092145534972233834231542677544921367642481) (21265045222864885022288593572239979895585768800625) := rfl
  have hBridge3 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt4 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge8 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge10 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge9.trans hBridge8
  have hInt11 : (21265045222864885022288593572239979895585768800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98061710846407815367550074859076234040417718216327839975862714619930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7092145534972233834231542677544921367642481 : Int) * (2663108246949836966809 : Int) * (98061710846407815367550074859076234040417718216327839975862714619930015625 : Int) = (18887151262753019308088237595012371739822391197682272112175413129 : Int) * 21265045222864885022288593572239979895585768800625 * 4611403823443017988656025 := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogP2 * (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (18887151262753019308088237595012371739822391197682272112175413129) (98061710846407815367550074859076234040417718216327839975862714619930015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98061710846407815367550074859076234040417718216327839975862714619930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98061710846407815367550074859076234040417718216327839975862714619930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18887151262753019308088237595012371739822391197682272112175413129 : Int) * 98061710846407815367550074859076234040417718216327839975862714619930015625 = (18887151262753019308088237595012371739822391197682272112175413129 : Int) * 98061710846407815367550074859076234040417718216327839975862714619930015625 := rfl
  have hBridge19 : (q11EdgeS000G035082F01LogP2 * (q11EdgeS000G035082F01LogY ^ 2)) = q11EdgeS000G035082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 2 q11EdgeS000G035082F01LogP2 q11EdgeS000G035082F01LogP3 q11EdgeS000G035082F01LogP2_exact hBridge19
theorem q11EdgeS000G035082F01LogP4_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F01LogP4 := by
  have hBridge1 : q11EdgeS000G035082F01LogP4 = N3.frac (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361) (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625) := rfl
  have hBridge2 : q11EdgeS000G035082F01LogP3 = N3.frac (18887151262753019308088237595012371739822391197682272112175413129) (98061710846407815367550074859076234040417718216327839975862714619930015625) := rfl
  have hBridge3 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt4 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge8 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge10 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge9.trans hBridge8
  have hInt11 : (98061710846407815367550074859076234040417718216327839975862714619930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18887151262753019308088237595012371739822391197682272112175413129 : Int) * (2663108246949836966809 : Int) * (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 : Int) = (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361 : Int) * 98061710846407815367550074859076234040417718216327839975862714619930015625 * 4611403823443017988656025 := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogP3 * (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361) (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361 : Int) * 452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 = (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361 : Int) * 452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 := rfl
  have hBridge19 : (q11EdgeS000G035082F01LogP3 * (q11EdgeS000G035082F01LogY ^ 2)) = q11EdgeS000G035082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 3 q11EdgeS000G035082F01LogP3 q11EdgeS000G035082F01LogP4 q11EdgeS000G035082F01LogP3_exact hBridge19
theorem q11EdgeS000G035082F01LogP5_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F01LogP5 := by
  have hBridge1 : q11EdgeS000G035082F01LogP5 = N3.frac (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049) (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625) := rfl
  have hBridge2 : q11EdgeS000G035082F01LogP4 = N3.frac (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361) (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625) := rfl
  have hBridge3 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt4 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge8 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge10 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge9.trans hBridge8
  have hInt11 : (452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50298528289226592847843102073385799130115448694167525121538129756236625938995835835361 : Int) * (2663108246949836966809 : Int) * (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 : Int) = (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049 : Int) * 452202148330488667506342866598702533632239376902339396926139091928862405660879651956535651000390625 * 4611403823443017988656025 := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogP4 * (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049) (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049 : Int) * 2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 = (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049 : Int) * 2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 := rfl
  have hBridge19 : (q11EdgeS000G035082F01LogP4 * (q11EdgeS000G035082F01LogY ^ 2)) = q11EdgeS000G035082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 4 q11EdgeS000G035082F01LogP4 q11EdgeS000G035082F01LogP5 q11EdgeS000G035082F01LogP4_exact hBridge19
theorem q11EdgeS000G035082F01LogP6_exact : (q11EdgeS000G035082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F01LogP6 := by
  have hBridge1 : q11EdgeS000G035082F01LogP6 = N3.frac (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641) (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625) := rfl
  have hBridge2 : q11EdgeS000G035082F01LogP5 = N3.frac (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049) (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625) := rfl
  have hBridge3 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hInt4 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge8 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge10 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge9.trans hBridge8
  have hInt11 : (2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133950425496479013920771255268950324134028224720030876770240487508003814709659766705580313667946998945533049 : Int) * (2663108246949836966809 : Int) * (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 : Int) = (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641 : Int) * 2085286715780362195016231934676005692531052917619256642944450166502213269488499328442632604252598363849608917349093759765625 * 4611403823443017988656025 := rfl
  have hBridge15 : (q11EdgeS000G035082F01LogP5 * (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641) (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641 : Int) * 9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 = (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641 : Int) * 9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 := rfl
  have hBridge19 : (q11EdgeS000G035082F01LogP5 * (q11EdgeS000G035082F01LogY ^ 2)) = q11EdgeS000G035082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01LogY ^ 2) 5 q11EdgeS000G035082F01LogP5 q11EdgeS000G035082F01LogP6 q11EdgeS000G035082F01LogP5_exact hBridge19
def q11EdgeS000G035082F01LogPositive : QI := ⟨((2995637906225 : Rat) / 1099511627776), ((2995637906227 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082F01LogPositive_exact : logPos q11EdgeS000G035082F01LogArgument q11EdgeS000G035082F01LogK = q11EdgeS000G035082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082F01LogArgument q11EdgeS000G035082F01LogK q11EdgeS000G035082F01LogDown q11EdgeS000G035082F01LogUp q11EdgeS000G035082F01LogY q11EdgeS000G035082F01LogH0 q11EdgeS000G035082F01LogP6 q11EdgeS000G035082F01LogPositive
    q11EdgeS000G035082F01LogDown_exact q11EdgeS000G035082F01LogUp_exact q11EdgeS000G035082F01LogY_exact q11EdgeS000G035082F01LogH0_exact q11EdgeS000G035082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01LogDown = N3.frac (1047906315579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082F01LogUp = N3.frac (261976578895) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G035082F01LogY = N3.frac (-51605312197) (2147417943355) := rfl
  have hBridge7 : q11EdgeS000G035082F01LogH0 = N3.frac (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012) (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125) := rfl
  have hBridge8 : q11EdgeS000G035082F01LogP6 = N3.frac (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641) (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1047906315579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047906315578 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147417943355 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147417943354 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51605312197 : Int) * 1 < (0 : Int) * 2147417943355 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51605312196 rfl
  have hBridge16 : q11EdgeS000G035082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082F01LogY) = N3.frac (51605312197) (2147417943355) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51605312197) (2147417943355))
  have hInt18 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51605312197 : Int) * (1445381975282912413323879554342610789696004228574190091980186313701396899651458038748121127113442401417770641022298136883994012 : Int) * (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) = (-74589388078391232488985506877075656902323008939003227873061660656787165641521372575842113811860716560541449353696510592309951761538564364 : Int) * 2147417943355 * 1445103694035791001146248730730471944924019671910144853560503965386033795755530034610744394747050666147778979722921975517578125 := rfl
  have hBridge22 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0) = N3.frac (-74589388078391232488985506877075656902323008939003227873061660656787165641521372575842113811860716560541449353696510592309951761538564364) (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74589388078391232488985506877075656902323008939003227873061660656787165641521372575842113811860716560541449353696510592309951761538564364 : Int) * (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) = (-149178776156782464977971013754151313804646017878006455746123321313574331283042745151684227623721433121082898707393021184619903523077128728 : Int) * 1 * 3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) = N3.frac (-149178776156782464977971013754151313804646017878006455746123321313574331283042745151684227623721433121082898707393021184619903523077128728) (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20649783825699421887568659004864778412670405993389744128306555436383712410071694752391748644697902298095268583337316011740117963066753101579279400994764404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51605312197 : Int) * (356724482822112971794705285078341211712278609841418027852306450901895033004838819042291677344387130451307950342021486661825570641 : Int) * (20649783825699421887568659004864778412670405993389744128306555436383712410071694752391748644697902298095268583337316011740117963066753101579279400994764404296875 : Int) = (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * 2147417943355 * 9616099134124496181018667617886785724934494999252224467220080292735350356598303498388599849177077194440395983648058508163940210063036772812744140625 := rfl
  have hBridge32 : ((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) = N3.frac (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277) (20649783825699421887568659004864778412670405993389744128306555436383712410071694752391748644697902298095268583337316011740117963066753101579279400994764404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147417943355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51605312197 : Int) * (-51605312197 : Int) * (4611403823443017988656025 : Int) = (2663108246949836966809 : Int) * 2147417943355 * 2147417943355 := rfl
  have hBridge37 : (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) = N3.frac (2663108246949836966809) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082F01LogY ^ 2) = (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogY) := pow_two q11EdgeS000G035082F01LogY
  have hBridge39 : (q11EdgeS000G035082F01LogY ^ 2) = N3.frac (2663108246949836966809) (4611403823443017988656025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4611403823443017988656025 - (2663108246949836966809 : Int) * 1) * (4611403823443017988656025 : Int) = (4608740715196068151689216 : Int) * 1 * 4611403823443017988656025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2)) = N3.frac (4608740715196068151689216) (4611403823443017988656025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20649783825699421887568659004864778412670405993389744128306555436383712410071694752391748644697902298095268583337316011740117963066753101579279400994764404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4611403823443017988656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20637858474611238010654833427862470822390264108182334228922022748862088754497308613061747015097691821888707038962938773540182206178905930299901948723200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4608740715196068151689216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * 4611403823443017988656025 * (20637858474611238010654833427862470822390264108182334228922022748862088754497308613061747015097691821888707038962938773540182206178905930299901948723200000000000 : Int) = (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * 20649783825699421887568659004864778412670405993389744128306555436383712410071694752391748644697902298095268583337316011740117963066753101579279400994764404296875 * (4608740715196068151689216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))) = N3.frac (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277) (20637858474611238010654833427862470822390264108182334228922022748862088754497308613061747015097691821888707038962938773540182206178905930299901948723200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20637858474611238010654833427862470822390264108182334228922022748862088754497308613061747015097691821888707038962938773540182206178905930299901948723200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * (10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 : Int) = (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * 1 * 20637858474611238010654833427862470822390264108182334228922022748862088754497308613061747015097691821888707038962938773540182206178905930299901948723200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2)))) = N3.frac (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277) (10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G035082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G035082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261976578895 : Int) * 1099511627776 - (1047906315579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G035082F01LogUp - q11EdgeS000G035082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047906315579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1047906315579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1047906315579 : Int) = (1 : Int) * 1099511627776 * (1047906315579 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082F01LogUp - q11EdgeS000G035082F01LogDown) / q11EdgeS000G035082F01LogDown) = N3.frac (1) (1047906315579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (476734530763519598046126652183623075997215100899011920688098725498714250228887828961726356048756681085629132600043885668778208962732726989927735015505920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-149178776156782464977971013754151313804646017878006455746123321313574331283042745151684227623721433121082898707393021184619903523077128728 : Int) * 10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 - (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * 3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375) * (476734530763519598046126652183623075997215100899011920688098725498714250228887828961726356048756681085629132600043885668778208962732726989927735015505920000000000 : Int) = (-22917543317229459222662363930451173395601149560699175108433312021375990376752434657675959946621163951323867373006790725157820906727546054202898806546724429975639 : Int) * 3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 * 10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) = N3.frac (-22917543317229459222662363930451173395601149560699175108433312021375990376752434657675959946621163951323867373006790725157820906727546054202898806546724429975639) (476734530763519598046126652183623075997215100899011920688098725498714250228887828961726356048756681085629132600043885668778208962732726989927735015505920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (476734530763519598046126652183623075997215100899011920688098725498714250228887828961726356048756681085629132600043885668778208962732726989927735015505920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22917543317229459222662363930451173395601149560699175108433312021375990376752434657675959946621163951323867373006790725157820906727546054202898806546724429975639 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 476734530763519598046126652183623075997215100899011920688098725498714250228887828961726356048756681085629132600043885668778208962732726989927735015505920000000000) * (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 : Int) = (63421447274413038240798416891638328292348478445459511589342396081045465425117332616563617207026481113483823100186208139083490162083987204533600129764800046784987874452197 : Int) * 476734530763519598046126652183623075997215100899011920688098725498714250228887828961726356048756681085629132600043885668778208962732726989927735015505920000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogK : Rat) * L2.lo)) = N3.frac (63421447274413038240798416891638328292348478445459511589342396081045465425117332616563617207026481113483823100186208139083490162083987204533600129764800046784987874452197) (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-149178776156782464977971013754151313804646017878006455746123321313574331283042745151684227623721433121082898707393021184619903523077128728 : Int) * 10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 + (18408878304348503524669221628073683833303410599111533988502315805309345397138326268342250555691889752568712284388191747265579934886482408277 : Int) * 3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375) * (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 : Int) = (-114587716586147296104806917875646858349608567411325833611180384410090423181074103386326882159627913020645217108304300560102359458250385683777796102816067277254221 : Int) * 3103241602581051491442093896918509250797265155592845125793035074406598802321864435291736696153305806951046257137697356417091278838037109375 * 10318929237305619005327416713931235411195132054091167114461011374431044377248654306530873507548845910944353519481469386770091103089452965149950974361600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) = N3.frac (-114587716586147296104806917875646858349608567411325833611180384410090423181074103386326882159627913020645217108304300560102359458250385683777796102816067277254221) (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047906315579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-114587716586147296104806917875646858349608567411325833611180384410090423181074103386326882159627913020645217108304300560102359458250385683777796102816067277254221 : Int) * 1047906315579 + (1 : Int) * 2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000) * (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 : Int) = (-114587716583872595954249521336760745553444097240147556786517067707050578196044596235382425350612699396492208051341461836281198205632646969656206980153667277254221 : Int) * 2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 * 1047906315579 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogUp - q11EdgeS000G035082F01LogDown) / q11EdgeS000G035082F01LogDown)) = N3.frac (-114587716583872595954249521336760745553444097240147556786517067707050578196044596235382425350612699396492208051341461836281198205632646969656206980153667277254221) (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-114587716583872595954249521336760745553444097240147556786517067707050578196044596235382425350612699396492208051341461836281198205632646969656206980153667277254221 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000) * (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 : Int) = (63421447274435252109632371861665335259003597425996823896721241729656887418295843862295762318228345146094776771423196668489940249779357917568110395700684904328176631291163 : Int) * 2383672653817597990230633260918115379986075504495059603440493627493571251144439144808631780243783405428145663000219428343891044813663634949638675077529600000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogUp - q11EdgeS000G035082F01LogDown) / q11EdgeS000G035082F01LogDown)) + ((q11EdgeS000G035082F01LogK : Rat) * L2.hi)) = N3.frac (63421447274435252109632371861665335259003597425996823896721241729656887418295843862295762318228345146094776771423196668489940249779357917568110395700684904328176631291163) (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995637906225 : Int) * 23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 ≤ (63421447274413038240798416891638328292348478445459511589342396081045465425117332616563617207026481113483823100186208139083490162083987204533600129764800046784987874452197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6488851085676378840877406745675977142895765432420387176695590819234318622251064790608011273425436372612775259021542068420903619001420782576021125322973319357447769423872 rfl
  have hInt115 : (63421447274413038240798416891638328292348478445459511589342396081045465425117332616563617207026481113483823100186208139083490162083987204533600129764800046784987874452197 : Int) * 1099511627776 < ((2995637906225 : Int)+1) * 23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16789202174261101532468621192977493364780753166164179263152979761757588127206348732913783455517760946021459731214975786499907365507013152479044060981026680642552230576127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogK : Rat) * L2.lo))) = N3.frac (2995637906225) 1099511627776 := root129_rdn_cert (2995637906225 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995637906227 : Int)-1) * 23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 < (63421447274435252109632371861665335259003597425996823896721241729656887418295843862295762318228345146094776771423196668489940249779357917568110395700684904328176631291163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7635204906563282621811099395284530928753165024028855749446130063993679812066055372888270765979457443482949696711403249135093742825149809668359707240315572990806734143487 rfl
  have hInt119 : (63421447274435252109632371861665335259003597425996823896721241729656887418295843862295762318228345146094776771423196668489940249779357917568110395700684904328176631291163 : Int) * 1099511627776 ≤ (2995637906227 : Int) * 23278053259937480373346027938653470507676518598584566439848570580991906749457413523521794728943197318634234990236517854920810984508433935055065186304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15642848353374197751534928543368939578923353574555710690402440516998226937391358150633523962963739875151285293525114605785717241683284125386705479063684427009193265856512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogUp - q11EdgeS000G035082F01LogDown) / q11EdgeS000G035082F01LogDown)) + ((q11EdgeS000G035082F01LogK : Rat) * L2.hi))) = N3.frac (2995637906227) 1099511627776 := root129_rup_cert (2995637906227 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082F01LogPositive.lo = N3.frac (2995637906225) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082F01LogPositive.hi = N3.frac (2995637906227) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995637906225 : Int) * 1099511627776 = (2995637906225 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogK : Rat) * L2.lo))) = q11EdgeS000G035082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995637906227 : Int) * 1099511627776 = (2995637906227 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082F01LogY * q11EdgeS000G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F01LogY) * q11EdgeS000G035082F01LogP6) / ((1 : Rat) - (q11EdgeS000G035082F01LogY ^ 2))))) + ((q11EdgeS000G035082F01LogUp - q11EdgeS000G035082F01LogDown) / q11EdgeS000G035082F01LogDown)) + ((q11EdgeS000G035082F01LogK : Rat) * L2.hi))) = q11EdgeS000G035082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082F01LogValue : QI := ⟨((2995637906225 : Rat) / 1099511627776), ((2995637906227 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082F01LogValue_exact : logI q11EdgeS000G035082F01LogArgument = q11EdgeS000G035082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082F01LogArgument q11EdgeS000G035082F01LogK q11EdgeS000G035082F01LogPositive q11EdgeS000G035082F01LogValue q11EdgeS000G035082F01LogK_exact q11EdgeS000G035082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01LogArgument = N3.frac (38179184723706892390334979270867430509641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (38179184723706892390334979270867430509641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38179184723706892390334979270867430509640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F01LogPositive.lo = N3.frac (2995637906225) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082F01LogPositive.hi = N3.frac (2995637906227) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082F01LogValue.lo = N3.frac (2995637906225) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082F01LogValue.hi = N3.frac (2995637906227) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2995637906225 : Int) * 1099511627776 = (2995637906225 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082F01LogPositive.lo = q11EdgeS000G035082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995637906227 : Int) * 1099511627776 = (2995637906227 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082F01LogPositive.hi = q11EdgeS000G035082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082F01AtanMagnitude : Rat := ((195370059980856233629 : Rat) / 3118394905000000000)
def q11EdgeS000G035082F01AtanReduced : Rat := ((3118394905000000000 : Rat) / 195370059980856233629)
def q11EdgeS000G035082F01AtanRatio : Rat := ((3118394905000000000 : Rat) / 195370059980856233629)
def q11EdgeS000G035082F01AtanDown : Rat := ((17549830605 : Rat) / 1099511627776)
def q11EdgeS000G035082F01AtanUp : Rat := ((8774915303 : Rat) / 549755813888)
def q11EdgeS000G035082F01AtanIndex : Nat := 0
theorem q11EdgeS000G035082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082F01AtanArgument = q11EdgeS000G035082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082F01AtanArgument = N3.frac (195370059980856233629) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (195370059980856233629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195370059980856233629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082F01AtanMagnitude = N3.frac (195370059980856233629) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195370059980856233629 : Int) * 3118394905000000000 = (195370059980856233629 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082F01AtanArgument = q11EdgeS000G035082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082F01AtanMagnitude = q11EdgeS000G035082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G035082F01AtanMagnitude = N3.frac (195370059980856233629) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (195370059980856233629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192251665075856233628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (195370059980856233629 : Int) = (3118394905000000000 : Int) * 1 * (195370059980856233629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082F01AtanMagnitude) = N3.frac (3118394905000000000) (195370059980856233629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082F01AtanReduced = N3.frac (3118394905000000000) (195370059980856233629) := rfl
  have hInt14 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 195370059980856233629 = (3118394905000000000 : Int) * 195370059980856233629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082F01AtanMagnitude) = q11EdgeS000G035082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082F01AtanIndex_exact : atIdx q11EdgeS000G035082F01AtanReduced = q11EdgeS000G035082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G035082F01AtanReduced = N3.frac (3118394905000000000) (195370059980856233629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (195370059980856233629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195370059980856233628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 195370059980856233629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170422900740856233628 rfl
  have hBridge13 : q11EdgeS000G035082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082F01AtanIndex]
theorem q11EdgeS000G035082F01AtanRatio_exact : (q11EdgeS000G035082F01AtanReduced - (q11EdgeS000G035082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082F01AtanReduced * ((q11EdgeS000G035082F01AtanIndex : Rat) / 4)) = q11EdgeS000G035082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G035082F01AtanReduced = N3.frac (3118394905000000000) (195370059980856233629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 195370059980856233629) * (195370059980856233629 : Int) = (3118394905000000000 : Int) * 195370059980856233629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082F01AtanReduced - ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (195370059980856233629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 195370059980856233629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082F01AtanReduced * ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082F01AtanReduced * ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (195370059980856233629 : Int) = (3118394905000000000 : Int) * 195370059980856233629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F01AtanReduced - ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F01AtanReduced * ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (195370059980856233629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082F01AtanRatio = N3.frac (3118394905000000000) (195370059980856233629) := rfl
  have hInt35 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (195370059980856233629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 195370059980856233629 = (3118394905000000000 : Int) * 195370059980856233629 := rfl
  have hBridge38 : ((q11EdgeS000G035082F01AtanReduced - ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F01AtanReduced * ((q11EdgeS000G035082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082F01AtanDown_exact : rdn q11EdgeS000G035082F01AtanRatio = q11EdgeS000G035082F01AtanDown := by
  have hBridge1 : q11EdgeS000G035082F01AtanRatio = N3.frac (3118394905000000000) (195370059980856233629) := rfl
  have hInt2 : 0 < (195370059980856233629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17549830605 : Int) * 195370059980856233629 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92218438232745584455 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((17549830605 : Int)+1) * 195370059980856233629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103151621748110649173 rfl
  have hBridge5 : (rdn q11EdgeS000G035082F01AtanRatio) = N3.frac (17549830605) 1099511627776 := root129_rdn_cert (17549830605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17549830605 : Int) * 1099511627776 = (17549830605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082F01AtanRatio) = q11EdgeS000G035082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082F01AtanUp_exact : rup q11EdgeS000G035082F01AtanRatio = q11EdgeS000G035082F01AtanUp := by
  have hBridge1 : q11EdgeS000G035082F01AtanRatio = N3.frac (3118394905000000000) (195370059980856233629) := rfl
  have hInt2 : 0 < (195370059980856233629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17549830606 : Int)-1) * 195370059980856233629 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92218438232745584454 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (17549830606 : Int) * 195370059980856233629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103151621748110649174 rfl
  have hBridge5 : (rup q11EdgeS000G035082F01AtanRatio) = N3.frac (17549830606) 1099511627776 := root129_rup_cert (17549830606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F01AtanUp = N3.frac (8774915303) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17549830606 : Int) * 549755813888 = (8774915303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082F01AtanRatio) = q11EdgeS000G035082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082F01AtanH0 : Rat := ((198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G035082F01AtanH1 : Rat := ((164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G035082F01AtanH2 : Rat := ((136022471331950952408685440592713464431441995341975603819640471861879853877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G035082F01AtanH3 : Rat := ((16073333056452654294746724424802703096085559185911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G035082F01AtanH4 : Rat := ((13295412046772543169773711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F01AtanP1 : Rat := ((307996554264194666025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082F01AtanP2 : Rat := ((94861877438617009511560577256061289300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082F01AtanP3 : Rat := ((29217131382126387483745784222908647802110893279959527698765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082F01AtanP4 : Rat := ((8998775791179194805171860148291388958622893416252329530800686799548371101625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082F01AtanP5 : Rat := ((2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082F01AtanP6 : Rat := ((853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082F01AtanH6_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 6 0 = q11EdgeS000G035082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082F01AtanH5_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 5 1 = q11EdgeS000G035082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-307996554264194666025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH6)) = q11EdgeS000G035082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F01AtanDown ^ 2) 5 0 q11EdgeS000G035082F01AtanH6 q11EdgeS000G035082F01AtanH5 q11EdgeS000G035082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_692624d03849038a : q11EdgeS000G035082F01AtanH4 = N3.frac (13295412046772543169773711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanH4_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 4 2 = q11EdgeS000G035082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH4 = N3.frac (13295412046772543169773711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_692624d03849038a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-307996554264194666025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-307996554264194666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH5) = N3.frac (-307996554264194666025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-307996554264194666025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295412046772543169773711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH5)) = N3.frac (13295412046772543169773711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295412046772543169773711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295412046772543169773711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH5)) = q11EdgeS000G035082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F01AtanDown ^ 2) 4 1 q11EdgeS000G035082F01AtanH5 q11EdgeS000G035082F01AtanH4 q11EdgeS000G035082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_769d8639a2a987fd : q11EdgeS000G035082F01AtanH3 = N3.frac (16073333056452654294746724424802703096085559185911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanH3_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 3 3 = q11EdgeS000G035082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH3 = N3.frac (16073333056452654294746724424802703096085559185911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_769d8639a2a987fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F01AtanH4 = N3.frac (13295412046772543169773711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_692624d03849038a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-307996554264194666025 : Int) * (13295412046772543169773711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-454993455325400784829819296630017161385540975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH4) = N3.frac (-454993455325400784829819296630017161385540975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-454993455325400784829819296630017161385540975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073333056452654294746724424802703096085559185911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH4)) = N3.frac (16073333056452654294746724424802703096085559185911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073333056452654294746724424802703096085559185911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073333056452654294746724424802703096085559185911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH4)) = q11EdgeS000G035082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F01AtanDown ^ 2) 3 2 q11EdgeS000G035082F01AtanH4 q11EdgeS000G035082F01AtanH3 q11EdgeS000G035082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_075b4643daf4647b : q11EdgeS000G035082F01AtanH2 = N3.frac (136022471331950952408685440592713464431441995341975603819640471861879853877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanH2_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 2 4 = q11EdgeS000G035082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH2 = N3.frac (136022471331950952408685440592713464431441995341975603819640471861879853877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_075b4643daf4647b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F01AtanH3 = N3.frac (16073333056452654294746724424802703096085559185911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_769d8639a2a987fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-307996554264194666025 : Int) * (16073333056452654294746724424802703096085559185911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4950531196928193845693392898252257454852943489411191144641127530373775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH3) = N3.frac (-4950531196928193845693392898252257454852943489411191144641127530373775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4950531196928193845693392898252257454852943489411191144641127530373775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136022471331950952408685440592713464431441995341975603819640471861879853877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH3)) = N3.frac (136022471331950952408685440592713464431441995341975603819640471861879853877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136022471331950952408685440592713464431441995341975603819640471861879853877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136022471331950952408685440592713464431441995341975603819640471861879853877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH3)) = q11EdgeS000G035082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F01AtanDown ^ 2) 2 3 q11EdgeS000G035082F01AtanH3 q11EdgeS000G035082F01AtanH2 q11EdgeS000G035082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1fbd7a29769284f : q11EdgeS000G035082F01AtanH1 = N3.frac (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanH1_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 1 5 = q11EdgeS000G035082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH1 = N3.frac (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1fbd7a29769284f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F01AtanH2 = N3.frac (136022471331950952408685440592713464431441995341975603819640471861879853877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_075b4643daf4647b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-307996554264194666025 : Int) * (136022471331950952408685440592713464431441995341975603819640471861879853877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-8378890494548218964866606831164156768191523120039614399410270633444117551052459556341963285785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH2) = N3.frac (-8378890494548218964866606831164156768191523120039614399410270633444117551052459556341963285785) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-8378890494548218964866606831164156768191523120039614399410270633444117551052459556341963285785 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH2)) = N3.frac (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH2)) = q11EdgeS000G035082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F01AtanDown ^ 2) 1 4 q11EdgeS000G035082F01AtanH2 q11EdgeS000G035082F01AtanH1 q11EdgeS000G035082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54dd61560fe5334d : q11EdgeS000G035082F01AtanH0 = N3.frac (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanH0_exact : hsum (-q11EdgeS000G035082F01AtanDown ^ 2) 0 6 = q11EdgeS000G035082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge8 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (-307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F01AtanH0 = N3.frac (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54dd61560fe5334d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F01AtanH1 = N3.frac (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1fbd7a29769284f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-307996554264194666025 : Int) * (164445865094426431687522071554562020354103673652102144442723972990410586532456164973099054804258997 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-16882919937359315324695799682121298700838485592063242547703984048155768494192651134778876969463041164250238486672158975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH1) = N3.frac (-16882919937359315324695799682121298700838485592063242547703984048155768494192651134778876969463041164250238486672158975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-16882919937359315324695799682121298700838485592063242547703984048155768494192651134778876969463041164250238486672158975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH1)) = N3.frac (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F01AtanDown ^ 2)) * q11EdgeS000G035082F01AtanH1)) = q11EdgeS000G035082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F01AtanDown ^ 2) 0 5 q11EdgeS000G035082F01AtanH1 q11EdgeS000G035082F01AtanH0 q11EdgeS000G035082F01AtanH1_exact hBridge33
theorem q11EdgeS000G035082F01AtanP0_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d7b5fca2c5ed6799 : q11EdgeS000G035082F01AtanP1 = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanP1_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP1 = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7b5fca2c5ed6799
  have hBridge2 : q11EdgeS000G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge10 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (307996554264194666025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01AtanP0 * (q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307996554264194666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (307996554264194666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F01AtanP0 * (q11EdgeS000G035082F01AtanDown ^ 2)) = q11EdgeS000G035082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01AtanDown ^ 2) 0 q11EdgeS000G035082F01AtanP0 q11EdgeS000G035082F01AtanP1 q11EdgeS000G035082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24bdc7d4f46b64d0 : q11EdgeS000G035082F01AtanP2 = N3.frac (94861877438617009511560577256061289300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanP2_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP2 = N3.frac (94861877438617009511560577256061289300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24bdc7d4f46b64d0
  have hBridge2 : q11EdgeS000G035082F01AtanP1 = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7b5fca2c5ed6799
  have hBridge3 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge10 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307996554264194666025 : Int) * (307996554264194666025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94861877438617009511560577256061289300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01AtanP1 * (q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (94861877438617009511560577256061289300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94861877438617009511560577256061289300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94861877438617009511560577256061289300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F01AtanP1 * (q11EdgeS000G035082F01AtanDown ^ 2)) = q11EdgeS000G035082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01AtanDown ^ 2) 1 q11EdgeS000G035082F01AtanP1 q11EdgeS000G035082F01AtanP2 q11EdgeS000G035082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_234cd313c00ec399 : q11EdgeS000G035082F01AtanP3 = N3.frac (29217131382126387483745784222908647802110893279959527698765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanP3_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP3 = N3.frac (29217131382126387483745784222908647802110893279959527698765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_234cd313c00ec399
  have hBridge2 : q11EdgeS000G035082F01AtanP2 = N3.frac (94861877438617009511560577256061289300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24bdc7d4f46b64d0
  have hBridge3 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge10 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94861877438617009511560577256061289300625 : Int) * (307996554264194666025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29217131382126387483745784222908647802110893279959527698765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01AtanP2 * (q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (29217131382126387483745784222908647802110893279959527698765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29217131382126387483745784222908647802110893279959527698765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29217131382126387483745784222908647802110893279959527698765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F01AtanP2 * (q11EdgeS000G035082F01AtanDown ^ 2)) = q11EdgeS000G035082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01AtanDown ^ 2) 2 q11EdgeS000G035082F01AtanP2 q11EdgeS000G035082F01AtanP3 q11EdgeS000G035082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40495b9128edafa2 : q11EdgeS000G035082F01AtanP4 = N3.frac (8998775791179194805171860148291388958622893416252329530800686799548371101625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanP4_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP4 = N3.frac (8998775791179194805171860148291388958622893416252329530800686799548371101625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40495b9128edafa2
  have hBridge2 : q11EdgeS000G035082F01AtanP3 = N3.frac (29217131382126387483745784222908647802110893279959527698765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_234cd313c00ec399
  have hBridge3 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge10 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29217131382126387483745784222908647802110893279959527698765625 : Int) * (307996554264194666025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8998775791179194805171860148291388958622893416252329530800686799548371101625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01AtanP3 * (q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (8998775791179194805171860148291388958622893416252329530800686799548371101625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8998775791179194805171860148291388958622893416252329530800686799548371101625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8998775791179194805171860148291388958622893416252329530800686799548371101625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F01AtanP3 * (q11EdgeS000G035082F01AtanDown ^ 2)) = q11EdgeS000G035082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01AtanDown ^ 2) 3 q11EdgeS000G035082F01AtanP3 q11EdgeS000G035082F01AtanP4 q11EdgeS000G035082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99dfccaf7cb3c884 : q11EdgeS000G035082F01AtanP5 = N3.frac (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanP5_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP5 = N3.frac (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99dfccaf7cb3c884
  have hBridge2 : q11EdgeS000G035082F01AtanP4 = N3.frac (8998775791179194805171860148291388958622893416252329530800686799548371101625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40495b9128edafa2
  have hBridge3 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge10 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8998775791179194805171860148291388958622893416252329530800686799548371101625390625 : Int) * (307996554264194666025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01AtanP4 * (q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F01AtanP4 * (q11EdgeS000G035082F01AtanDown ^ 2)) = q11EdgeS000G035082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01AtanDown ^ 2) 4 q11EdgeS000G035082F01AtanP4 q11EdgeS000G035082F01AtanP5 q11EdgeS000G035082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acc4582c0dea3816 : q11EdgeS000G035082F01AtanP6 = N3.frac (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanP6_exact : (q11EdgeS000G035082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G035082F01AtanP6 = N3.frac (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acc4582c0dea3816
  have hBridge2 : q11EdgeS000G035082F01AtanP5 = N3.frac (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99dfccaf7cb3c884
  have hBridge3 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17549830605 : Int) * (17549830605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307996554264194666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F01AtanDown ^ 2) = (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanDown) := pow_two q11EdgeS000G035082F01AtanDown
  have hBridge10 : (q11EdgeS000G035082F01AtanDown ^ 2) = N3.frac (307996554264194666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2771591936279244161272076815924471321735350238021752959985003902612319455461112135430587660832041015625 : Int) * (307996554264194666025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F01AtanP5 * (q11EdgeS000G035082F01AtanDown ^ 2)) = N3.frac (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F01AtanP5 * (q11EdgeS000G035082F01AtanDown ^ 2)) = q11EdgeS000G035082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F01AtanDown ^ 2) 5 q11EdgeS000G035082F01AtanP5 q11EdgeS000G035082F01AtanP6 q11EdgeS000G035082F01AtanP5_exact hBridge19
def q11EdgeS000G035082F01AtanSeries : QI := ⟨((54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Rat) / (1001 * 2 ^ 520)), ((54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G035082F01AtanShifted : QI := ⟨((54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Rat) / (1001 * 2 ^ 520)), ((54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G035082F01AtanPositive : QI := ⟨((509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G035082F01AtanValue : QI := ⟨((53423765179 : Rat) / 34359738368), ((854780242865 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_213511a9754a02ad : q11EdgeS000G035082F01AtanSeries.lo = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79c1c071b5af8620 : q11EdgeS000G035082F01AtanSeries.hi = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanSeries_exact : atser q11EdgeS000G035082F01AtanRatio = q11EdgeS000G035082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082F01AtanRatio q11EdgeS000G035082F01AtanDown q11EdgeS000G035082F01AtanUp q11EdgeS000G035082F01AtanH0 q11EdgeS000G035082F01AtanP6 q11EdgeS000G035082F01AtanSeries
    q11EdgeS000G035082F01AtanDown_exact q11EdgeS000G035082F01AtanUp_exact q11EdgeS000G035082F01AtanH0_exact q11EdgeS000G035082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01AtanDown = N3.frac (17549830605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082F01AtanUp = N3.frac (8774915303) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G035082F01AtanH0 = N3.frac (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54dd61560fe5334d
  have hBridge7 : q11EdgeS000G035082F01AtanP6 = N3.frac (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acc4582c0dea3816
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17549830605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17549830605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (17549830605 : Int) * (198816357692754602088181080444549793024686507562258147245413066469581711126802579335347913325601149979400294003414884830977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (3489193399010931902481757234367726963071058790946681975438146679794764415481428942612429367604522391931674399247128520319230406651085 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanH0) = N3.frac (3489193399010931902481757234367726963071058790946681975438146679794764415481428942612429367604522391931674399247128520319230406651085) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17549830605 : Int) * (853640766200434589359297908054737064907624275764340868285242373629439285288162382306360688726348082222167205992148681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) = N3.frac (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) / (13 : Rat)) = N3.frac (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3489193399010931902481757234367726963071058790946681975438146679794764415481428942612429367604522391931674399247128520319230406651085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanH0) - ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) / (13 : Rat))) = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3489193399010931902481757234367726963071058790946681975438146679794764415481428942612429367604522391931674399247128520319230406651085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14981250844340036520638413768091500556943696012649989137884620478564778497939518421209879301178542043265646441148350322767042236328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (54836287866012181092010217707961557641333833530398763058063832161539592390378266799886290244146279834117336615365859101647082368729809578769561370465543078105 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanH0) + ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) / (13 : Rat))) = N3.frac (54836287866012181092010217707961557641333833530398763058063832161539592390378266799886290244146279834117336615365859101647082368729809578769561370465543078105) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8774915303 : Int) * 1099511627776 - (17549830605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082F01AtanUp - q11EdgeS000G035082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((54836287866012181092010217707961557641333833530398763058063832161539592390378266799886290244146279834117336615365859101647082368729809578769561370465543078105 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanH0) + ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F01AtanUp - q11EdgeS000G035082F01AtanDown)) = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082F01AtanSeries.lo = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_213511a9754a02ad
  have hBridge52 : q11EdgeS000G035082F01AtanSeries.hi = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c1c071b5af8620
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanH0) - ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) / (13 : Rat))) = q11EdgeS000G035082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanH0) + ((q11EdgeS000G035082F01AtanDown * q11EdgeS000G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F01AtanUp - q11EdgeS000G035082F01AtanDown)) = q11EdgeS000G035082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_59756d3c2aecc104 : q11EdgeS000G035082F01AtanShifted.lo = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45aafba6ef8c506c : q11EdgeS000G035082F01AtanShifted.hi = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanShifted_exact : atanS q11EdgeS000G035082F01AtanReduced = q11EdgeS000G035082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082F01AtanReduced q11EdgeS000G035082F01AtanRatio q11EdgeS000G035082F01AtanIndex q11EdgeS000G035082F01AtanSeries q11EdgeS000G035082F01AtanShifted
    q11EdgeS000G035082F01AtanIndex_exact q11EdgeS000G035082F01AtanRatio_exact q11EdgeS000G035082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01AtanSeries.lo = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_213511a9754a02ad
  have hBridge5 : q11EdgeS000G035082F01AtanSeries.hi = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c1c071b5af8620
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082F01AtanSeries.lo) = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082F01AtanSeries.hi) = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082F01AtanShifted.lo = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59756d3c2aecc104
  have hBridge17 : q11EdgeS000G035082F01AtanShifted.hi = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45aafba6ef8c506c
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082F01AtanSeries.lo) = q11EdgeS000G035082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082F01AtanSeries.hi) = q11EdgeS000G035082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_57d6b9f7ee1933b2 : q11EdgeS000G035082F01AtanPositive.lo = N3.frac (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e92e813d34be819d : q11EdgeS000G035082F01AtanPositive.hi = N3.frac (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F01AtanPositive_exact : atanP q11EdgeS000G035082F01AtanMagnitude = q11EdgeS000G035082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082F01AtanMagnitude q11EdgeS000G035082F01AtanReduced q11EdgeS000G035082F01AtanShifted q11EdgeS000G035082F01AtanPositive
    q11EdgeS000G035082F01AtanReduced_exact q11EdgeS000G035082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01AtanMagnitude = N3.frac (195370059980856233629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (195370059980856233629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192251665075856233628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082F01AtanShifted.lo = N3.frac (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59756d3c2aecc104
  have hBridge24 : q11EdgeS000G035082F01AtanShifted.hi = N3.frac (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45aafba6ef8c506c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (54836287869137051390876525931574536468356793002453109798871468283549608506963263910444875629886706243283892078496845859699610398248153002424528944057139544281 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F01AtanShifted.hi) = N3.frac (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (54836287866012181092007910595331529275709655214678476966978062832353644292051032568332591268257597148280470293953477606172419459177872732819855245961148546855 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F01AtanShifted.lo) = N3.frac (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082F01AtanPositive.lo = N3.frac (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57d6b9f7ee1933b2
  have hBridge46 : q11EdgeS000G035082F01AtanPositive.hi = N3.frac (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e92e813d34be819d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F01AtanShifted.hi) = q11EdgeS000G035082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F01AtanShifted.lo) = q11EdgeS000G035082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082F01AtanValue_exact : atanI q11EdgeS000G035082F01AtanArgument = q11EdgeS000G035082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082F01AtanArgument q11EdgeS000G035082F01AtanMagnitude q11EdgeS000G035082F01AtanPositive q11EdgeS000G035082F01AtanValue
    q11EdgeS000G035082F01AtanMagnitude_exact q11EdgeS000G035082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01AtanArgument = N3.frac (195370059980856233629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (195370059980856233629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195370059980856233629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F01AtanPositive.lo = N3.frac (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57d6b9f7ee1933b2
  have hBridge10 : q11EdgeS000G035082F01AtanPositive.hi = N3.frac (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e92e813d34be819d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1709560485728 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2060623376525318776162484243522638710070100254522830927750044832151866409673578526306059241119666587542761718903285831778576295666992868334989088061290488901416527748661248 rfl
  have hInt13 : (509467581364336592305170508177873879289958347188959012100830451831756018888368458906570427150320835142723001377196608648419957967075503734221752263344468343966470150270562423 : Int) * 1099511627776 < ((1709560485728 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 325605776473878482412157804408920036426815768554387954499527421114271126610434344417509277000703339543260995362265477276244071084576134976303196523635247111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G035082F01AtanPositive.lo) = N3.frac (1709560485728) 1099511627776 := root129_rdn_cert (1709560485728 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1709560485730 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2060625178132320404572778272136097346008707370584723107885936040852193842018491561314936115271351287671594821615631954073515720855487517786906683540299967319828135344603135 rfl
  have hInt17 : (509467581364634603161422012263483301783357904735333888061953934277454240667421372205055620992072100035819937344193627298222916928402814402865948914141862323856050543661076361 : Int) * 1099511627776 ≤ (1709560485730 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 325605774672271480783747510380306577790877161438326062319391529905570799178089431382500400126551654843132162259553131153949131659387640326851278928156237632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G035082F01AtanPositive.hi) = N3.frac (1709560485730) 1099511627776 := root129_rup_cert (1709560485730 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082F01AtanValue.lo = N3.frac (53423765179) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G035082F01AtanValue.hi = N3.frac (854780242865) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709560485728 : Int) * 34359738368 = (53423765179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082F01AtanPositive.lo) = q11EdgeS000G035082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709560485730 : Int) * 549755813888 = (854780242865 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082F01AtanPositive.hi) = q11EdgeS000G035082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082F01 : EV := ⟨⟨((1661735640485 : Rat) / 1099511627776), ((830867820245 : Rat) / 549755813888)⟩, ⟨((2995637906225 : Rat) / 2199023255552), ((2995637906227 : Rat) / 2199023255552)⟩, ⟨((53423765179 : Rat) / 34359738368), ((854780242865 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G035082F01AtU_exact : edge q11EdgeS000G035082F01U q11EdgeS000G035082Y = q11EdgeS000G035082F01 := by
  refine q11Edge082_exact q11EdgeS000G035082F01U q11EdgeS000G035082Y q11EdgeS000G035082F01LogArgument q11EdgeS000G035082F01AtanArgument q11EdgeS000G035082F01LogValue q11EdgeS000G035082F01AtanValue q11EdgeS000G035082F01
    q11EdgeS000G035082F01LogArgument_exact q11EdgeS000G035082F01AtanArgument_exact q11EdgeS000G035082F01LogValue_exact q11EdgeS000G035082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F01U = N3.frac (195370059980856233629) (50037086961665605000) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (195370059980856233629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195370059980856233629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082F01LogValue.lo = N3.frac (2995637906225) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082F01LogValue.hi = N3.frac (2995637906227) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2995637906225 : Int) * (2199023255552 : Int) = (2995637906225 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) = N3.frac (2995637906225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995637906227 : Int) * (2199023255552 : Int) = (2995637906227 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) = N3.frac (2995637906227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082F01AtanValue.lo = N3.frac (53423765179) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G035082F01AtanValue.hi = N3.frac (854780242865) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2995637906225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796614650673 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) - (1 : Rat)) = N3.frac (796614650673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195370059980856233629 : Int) * (796614650673 : Int) * (110032717868780430931483688960000 : Int) = (155634652083612845619800310082317 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) - (1 : Rat))) = N3.frac (155634652083612845619800310082317) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5372691302186544479076352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (53423765179 : Int) * (5372691302186544479076352 : Int) = (520613741062843790609375 : Int) * 10007417392333121 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.lo) = N3.frac (520613741062843790609375) (5372691302186544479076352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5372691302186544479076352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((155634652083612845619800310082317 : Int) * 5372691302186544479076352 + (520613741062843790609375 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (166296821500579886451480310082317 : Int) * 110032717868780430931483688960000 * 5372691302186544479076352 := rfl
  have hBridge57 : ((q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.lo)) = N3.frac (166296821500579886451480310082317) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995637906227 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796614650675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) - (1 : Rat)) = N3.frac (796614650675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4401308714751217237259347558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (195370059980856233629 : Int) * (796614650675 : Int) * (4401308714751217237259347558400 : Int) = (6225386083360143429590480901983 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) - (1 : Rat))) = N3.frac (6225386083360143429590480901983) (4401308714751217237259347558400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (854780242865 : Int) * (85963060834984711665221632 : Int) = (8329819857015245633828125 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.hi) = N3.frac (8329819857015245633828125) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4401308714751217237259347558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4401308714751217237259347558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6225386083360143429590480901983 : Int) * 85963060834984711665221632 + (8329819857015245633828125 : Int) * 4401308714751217237259347558400) * (4401308714751217237259347558400 : Int) = (6651872860039324006042480901983 : Int) * 4401308714751217237259347558400 * 85963060834984711665221632 := rfl
  have hBridge77 : ((q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.hi)) = N3.frac (6651872860039324006042480901983) (4401308714751217237259347558400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1661735640485 : Int) * 110032717868780430931483688960000 ≤ (166296821500579886451480310082317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94352300429011158145465678036992 rfl
  have hInt80 : (166296821500579886451480310082317 : Int) * 1099511627776 < ((1661735640485 : Int)+1) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680417439769272786018010923007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.lo))) = N3.frac (1661735640485) 1099511627776 := root129_rdn_cert (1661735640485 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4401308714751217237259347558400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1661735640490 : Int)-1) * 4401308714751217237259347558400 < (6651872860039324006042480901983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3902383204902446384638704222207 rfl
  have hInt84 : (6651872860039324006042480901983 : Int) * 1099511627776 ≤ (1661735640490 : Int) * 4401308714751217237259347558400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498925509848770852620643336192 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.hi))) = N3.frac (1661735640490) 1099511627776 := root129_rup_cert (1661735640490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082F01.g.lo = N3.frac (1661735640485) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1661735640485 : Int) * 1099511627776 = (1661735640485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.lo))) = q11EdgeS000G035082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082F01.g.hi = N3.frac (830867820245) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1661735640490 : Int) * 549755813888 = (830867820245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F01AtanValue.hi))) = q11EdgeS000G035082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082F01.l.lo = N3.frac (2995637906225) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2995637906225 : Int) * 2199023255552 = (2995637906225 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.lo) = q11EdgeS000G035082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082F01.l.hi = N3.frac (2995637906227) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995637906227 : Int) * 2199023255552 = (2995637906227 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F01LogValue.hi) = q11EdgeS000G035082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082F01.a.lo = N3.frac (53423765179) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53423765179 : Int) * 34359738368 = (53423765179 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G035082F01AtanValue.lo = q11EdgeS000G035082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082F01.a.hi = N3.frac (854780242865) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854780242865 : Int) * 549755813888 = (854780242865 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G035082F01AtanValue.hi = q11EdgeS000G035082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082F01_exact : edge (q11EdgeS000G035082X + frequencyEdge 1) q11EdgeS000G035082Y = q11EdgeS000G035082F01 := by
  rw [q11EdgeS000G035082F01U_exact]
  exact q11EdgeS000G035082F01AtU_exact

end Li2Lean.P0.Q11Data
end
