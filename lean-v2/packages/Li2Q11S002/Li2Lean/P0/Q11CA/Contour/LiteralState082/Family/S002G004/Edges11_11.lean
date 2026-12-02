/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G004.Coordinates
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
def q11EdgeS002G004082F02U : Rat := ((983259572907061325261 : Rat) / 200842443147102445000)
def q11EdgeS002G004082F02LogArgument : Rat := ((967682958934920632095427544368241636718121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082F02AtanArgument : Rat := ((983259572907061325261 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082F02U_exact : q11EdgeS002G004082X + frequencyEdge 2 = q11EdgeS002G004082F02U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 2 + (5 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (983259572907061325261 : Int) * 200842443147102445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G004082X + frequencyEdge 2) = N3.frac (983259572907061325261) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082F02U = N3.frac (983259572907061325261) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (983259572907061325261 : Int) * 200842443147102445000 = (983259572907061325261 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X + frequencyEdge 2) = q11EdgeS002G004082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082F02LogArgument_exact : q11EdgeS002G004082F02U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082F02LogArgument := by
  have hBridge1 : q11EdgeS002G004082F02U = N3.frac (983259572907061325261) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983259572907061325261 : Int) * (983259572907061325261 : Int) * (40337686969297077871785399324978025000000 : Int) = (966799387713376645730527544368241636718121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082F02U * q11EdgeS002G004082F02U) = N3.frac (966799387713376645730527544368241636718121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02U ^ 2) = (q11EdgeS002G004082F02U * q11EdgeS002G004082F02U) := pow_two q11EdgeS002G004082F02U
  have hBridge8 : (q11EdgeS002G004082F02U ^ 2) = N3.frac (966799387713376645730527544368241636718121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((966799387713376645730527544368241636718121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (967682958934920632095427544368241636718121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082F02U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (967682958934920632095427544368241636718121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082F02LogArgument = N3.frac (967682958934920632095427544368241636718121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (967682958934920632095427544368241636718121 : Int) * 40337686969297077871785399324978025000000 = (967682958934920632095427544368241636718121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082F02U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082F02AtanArgument_exact : q11EdgeS002G004082F02U / q11EdgeS002G004082Y = q11EdgeS002G004082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G004082F02U = N3.frac (983259572907061325261) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (983259572907061325261 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (983259572907061325261 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082F02U / q11EdgeS002G004082Y) = N3.frac (983259572907061325261) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082F02AtanArgument = N3.frac (983259572907061325261) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (983259572907061325261 : Int) * 29724925930000000000 = (983259572907061325261 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082F02U / q11EdgeS002G004082Y) = q11EdgeS002G004082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082F02LogK : Int := 5
def q11EdgeS002G004082F02LogDown : Rat := ((103034332749 : Rat) / 137438953472)
def q11EdgeS002G004082F02LogUp : Rat := ((824274661993 : Rat) / 1099511627776)
def q11EdgeS002G004082F02LogY : Rat := ((-34404620723 : Rat) / 240473286221)
theorem q11EdgeS002G004082F02LogK_exact : logRed q11EdgeS002G004082F02LogArgument = q11EdgeS002G004082F02LogK := by
  have hBridge1 : q11EdgeS002G004082F02LogArgument = N3.frac (967682958934920632095427544368241636718121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13801099096815552077809404516766140551719 : Int) * 967682958934920632095427544368241636718121 + (331082157009293165246726435620465057654617 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082F02LogArgument.num = (967682958934920632095427544368241636718121 : Int) ∧ q11EdgeS002G004082F02LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (-13801099096815552077809404516766140551719) (331082157009293165246726435620465057654617) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 967682958934920632095427544368241636718121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (967682958934920632095427544368241636718121 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 967682958934920632095427544368241636718121 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1290805983017506491897132778399296800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (967682958934920632095427544368241636718121 : Int) * 1 * (1290805983017506491897132778399296800000000 : Int) = (967682958934920632095427544368241636718121 : Int) * 40337686969297077871785399324978025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082F02LogArgument / pow2z (5 : Int)) = N3.frac (967682958934920632095427544368241636718121) (1290805983017506491897132778399296800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1290805983017506491897132778399296800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290805983017506491897132778399296799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (967682958934920632095427544368241636718121 : Int) * 3 ≤ (4 : Int) * 1290805983017506491897132778399296800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2260175055265264071302248480492462289845637 rfl
  have hBridge42 : (q11EdgeS002G004082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1290805983017506491897132778399296800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290805983017506491897132778399296799999999 rfl
  have hInt45 : (2 : Int) * 1290805983017506491897132778399296800000000 ≤ (967682958934920632095427544368241636718121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321436910769748912492017076306131310154363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G004082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 967682958934920632095427544368241636718121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G004082F02LogDown_exact : rdn (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK) = q11EdgeS002G004082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogArgument = N3.frac (967682958934920632095427544368241636718121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290805983017506491897132778399296800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967682958934920632095427544368241636718121 : Int) * 1 * (1290805983017506491897132778399296800000000 : Int) = (967682958934920632095427544368241636718121 : Int) * 40337686969297077871785399324978025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK) = N3.frac (967682958934920632095427544368241636718121) (1290805983017506491897132778399296800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1290805983017506491897132778399296800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824274661992 : Int) * 1290805983017506491897132778399296800000000 ≤ (967682958934920632095427544368241636718121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624291617435561325967614916352445586128896 rfl
  have hInt18 : (967682958934920632095427544368241636718121 : Int) * 1099511627776 < ((824274661992 : Int)+1) * 1290805983017506491897132778399296800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666514365581945165929517862046851213871103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK)) = N3.frac (824274661992) 1099511627776 := root129_rdn_cert (824274661992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F02LogDown = N3.frac (103034332749) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824274661992 : Int) * 137438953472 = (103034332749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK)) = q11EdgeS002G004082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F02LogUp_exact : rup (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK) = q11EdgeS002G004082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogArgument = N3.frac (967682958934920632095427544368241636718121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290805983017506491897132778399296800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967682958934920632095427544368241636718121 : Int) * 1 * (1290805983017506491897132778399296800000000 : Int) = (967682958934920632095427544368241636718121 : Int) * 40337686969297077871785399324978025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK) = N3.frac (967682958934920632095427544368241636718121) (1290805983017506491897132778399296800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1290805983017506491897132778399296800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824274661993 : Int)-1) * 1290805983017506491897132778399296800000000 < (967682958934920632095427544368241636718121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624291617435561325967614916352445586128895 rfl
  have hInt18 : (967682958934920632095427544368241636718121 : Int) * 1099511627776 ≤ (824274661993 : Int) * 1290805983017506491897132778399296800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666514365581945165929517862046851213871104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK)) = N3.frac (824274661993) 1099511627776 := root129_rup_cert (824274661993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F02LogUp = N3.frac (824274661993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824274661993 : Int) * 1099511627776 = (824274661993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082F02LogArgument / pow2z q11EdgeS002G004082F02LogK)) = q11EdgeS002G004082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F02LogY_exact : logCoordinate q11EdgeS002G004082F02LogDown = q11EdgeS002G004082F02LogY := by
  have hBridge1 : q11EdgeS002G004082F02LogDown = N3.frac (103034332749) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103034332749 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34404620723 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082F02LogDown - (1 : Rat)) = N3.frac (-34404620723) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103034332749 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240473286221 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082F02LogDown + (1 : Rat)) = N3.frac (240473286221) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34404620723 : Int) * 137438953472 * (240473286221 : Int) = (-34404620723 : Int) * 137438953472 * (240473286221 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082F02LogDown - (1 : Rat)) / (q11EdgeS002G004082F02LogDown + (1 : Rat))) = N3.frac (-34404620723) (240473286221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082F02LogDown = ((q11EdgeS002G004082F02LogDown - (1 : Rat)) / (q11EdgeS002G004082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082F02LogDown = N3.frac (-34404620723) (240473286221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt23 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34404620723 : Int) * 240473286221 = (-34404620723 : Int) * 240473286221 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082F02LogDown = q11EdgeS002G004082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082F02LogH0 : Rat := ((29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804 : Rat) / 29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045)
def q11EdgeS002G004082F02LogH1 : Rat := ((169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071 : Rat) / 503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245)
def q11EdgeS002G004082F02LogH2 : Rat := ((1766235467931098544902245968742773248025990608299006629010749544900064 : Rat) / 8701889091930394238190693305371012131396607585690304993711504697149445)
def q11EdgeS002G004082F02LogH3 : Rat := ((4369034676267573531904519336484212848290893915 : Rat) / 30096075159441995272510419278424921295713845529)
def q11EdgeS002G004082F02LogH4 : Rat := ((58795865144458018404892 : Rat) / 520446612473342896147569)
def q11EdgeS002G004082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F02LogP1 : Rat := ((1183677927093481042729 : Rat) / 57827401385926988460841)
def q11EdgeS002G004082F02LogP2 : Rat := ((1401093435088320222751260990915701123767441 : Rat) / 3344008351049110585834491030936102366190427281)
def q11EdgeS002G004082F02LogP3 : Rat := ((1658443372909627618451203496994908364563036530562704469579986489 : Rat) / 193375313154008760848682073452689158475480168570895666526922326603321)
def q11EdgeS002G004082F02LogP4 : Rat := ((1963062813847588993556859286433999325424990593244890897393593058922134300661451688481 : Rat) / 11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961)
def q11EdgeS002G004082F02LogP5 : Rat := ((2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649 : Rat) / 646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201)
def q11EdgeS002G004082F02LogP6 : Rat := ((2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121 : Rat) / 37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041)
theorem q11EdgeS002G004082F02LogH6_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 6 0 = q11EdgeS002G004082F02LogH6 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082F02LogH5_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 5 1 = q11EdgeS002G004082F02LogH5 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1183677927093481042729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57827401385926988460841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH6)) = q11EdgeS002G004082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 5 0 q11EdgeS002G004082F02LogH6 q11EdgeS002G004082F02LogH5 q11EdgeS002G004082F02LogH6_exact hBridge32
theorem q11EdgeS002G004082F02LogH4_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 4 2 = q11EdgeS002G004082F02LogH4 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH4 = N3.frac (58795865144458018404892) (520446612473342896147569) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1183677927093481042729 : Int) * (1 : Int) * (57827401385926988460841 : Int) = (107607084281225549339 : Int) * 57827401385926988460841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH5) = N3.frac (107607084281225549339) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520446612473342896147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57827401385926988460841 + (107607084281225549339 : Int) * 9) * (520446612473342896147569 : Int) = (58795865144458018404892 : Int) * 9 * 57827401385926988460841 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH5)) = N3.frac (58795865144458018404892) (520446612473342896147569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520446612473342896147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520446612473342896147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58795865144458018404892 : Int) * 520446612473342896147569 = (58795865144458018404892 : Int) * 520446612473342896147569 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH5)) = q11EdgeS002G004082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 4 1 q11EdgeS002G004082F02LogH5 q11EdgeS002G004082F02LogH4 q11EdgeS002G004082F02LogH5_exact hBridge32
theorem q11EdgeS002G004082F02LogH3_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 3 3 = q11EdgeS002G004082F02LogH3 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH3 = N3.frac (4369034676267573531904519336484212848290893915) (30096075159441995272510419278424921295713845529) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F02LogH4 = N3.frac (58795865144458018404892) (520446612473342896147569) := rfl
  have hInt19 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520446612473342896147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30096075159441995272510419278424921295713845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1183677927093481042729 : Int) * (58795865144458018404892 : Int) * (30096075159441995272510419278424921295713845529 : Int) = (69595367775859921545888010994938377474630268 : Int) * 57827401385926988460841 * 520446612473342896147569 := rfl
  have hBridge23 : ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH4) = N3.frac (69595367775859921545888010994938377474630268) (30096075159441995272510419278424921295713845529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30096075159441995272510419278424921295713845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30096075159441995272510419278424921295713845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30096075159441995272510419278424921295713845529 + (69595367775859921545888010994938377474630268 : Int) * 7) * (30096075159441995272510419278424921295713845529 : Int) = (4369034676267573531904519336484212848290893915 : Int) * 7 * 30096075159441995272510419278424921295713845529 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH4)) = N3.frac (4369034676267573531904519336484212848290893915) (30096075159441995272510419278424921295713845529) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30096075159441995272510419278424921295713845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30096075159441995272510419278424921295713845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4369034676267573531904519336484212848290893915 : Int) * 30096075159441995272510419278424921295713845529 = (4369034676267573531904519336484212848290893915 : Int) * 30096075159441995272510419278424921295713845529 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH4)) = q11EdgeS002G004082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 3 2 q11EdgeS002G004082F02LogH4 q11EdgeS002G004082F02LogH3 q11EdgeS002G004082F02LogH4_exact hBridge32
theorem q11EdgeS002G004082F02LogH2_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 2 4 = q11EdgeS002G004082F02LogH2 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH2 = N3.frac (1766235467931098544902245968742773248025990608299006629010749544900064) (8701889091930394238190693305371012131396607585690304993711504697149445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F02LogH3 = N3.frac (4369034676267573531904519336484212848290893915) (30096075159441995272510419278424921295713845529) := rfl
  have hInt19 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30096075159441995272510419278424921295713845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1740377818386078847638138661074202426279321517138060998742300939429889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1183677927093481042729 : Int) * (4369034676267573531904519336484212848290893915 : Int) * (1740377818386078847638138661074202426279321517138060998742300939429889 : Int) = (5171529909003939452821461533714164349333818232189126053689721094035 : Int) * 57827401385926988460841 * 30096075159441995272510419278424921295713845529 := rfl
  have hBridge23 : ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH3) = N3.frac (5171529909003939452821461533714164349333818232189126053689721094035) (1740377818386078847638138661074202426279321517138060998742300939429889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1740377818386078847638138661074202426279321517138060998742300939429889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8701889091930394238190693305371012131396607585690304993711504697149445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1740377818386078847638138661074202426279321517138060998742300939429889 + (5171529909003939452821461533714164349333818232189126053689721094035 : Int) * 5) * (8701889091930394238190693305371012131396607585690304993711504697149445 : Int) = (1766235467931098544902245968742773248025990608299006629010749544900064 : Int) * 5 * 1740377818386078847638138661074202426279321517138060998742300939429889 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH3)) = N3.frac (1766235467931098544902245968742773248025990608299006629010749544900064) (8701889091930394238190693305371012131396607585690304993711504697149445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8701889091930394238190693305371012131396607585690304993711504697149445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8701889091930394238190693305371012131396607585690304993711504697149445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1766235467931098544902245968742773248025990608299006629010749544900064 : Int) * 8701889091930394238190693305371012131396607585690304993711504697149445 = (1766235467931098544902245968742773248025990608299006629010749544900064 : Int) * 8701889091930394238190693305371012131396607585690304993711504697149445 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH3)) = q11EdgeS002G004082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 2 3 q11EdgeS002G004082F02LogH3 q11EdgeS002G004082F02LogH2 q11EdgeS002G004082F02LogH3_exact hBridge32
theorem q11EdgeS002G004082F02LogH1_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 1 5 = q11EdgeS002G004082F02LogH1 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH1 = N3.frac (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071) (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F02LogH2 = N3.frac (1766235467931098544902245968742773248025990608299006629010749544900064) (8701889091930394238190693305371012131396607585690304993711504697149445) := rfl
  have hInt19 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8701889091930394238190693305371012131396607585690304993711504697149445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1183677927093481042729 : Int) * (1766235467931098544902245968742773248025990608299006629010749544900064 : Int) * (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) = (2090653937439667237709749258229469214986572589761512905743654222718309306894448186818834656 : Int) * 57827401385926988460841 * 8701889091930394238190693305371012131396607585690304993711504697149445 := rfl
  have hBridge23 : ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH2) = N3.frac (2090653937439667237709749258229469214986572589761512905743654222718309306894448186818834656) (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 + (2090653937439667237709749258229469214986572589761512905743654222718309306894448186818834656 : Int) * 3) * (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) = (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071 : Int) * 3 * 503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH2)) = N3.frac (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071) (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071 : Int) * 503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 = (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071 : Int) * 503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH2)) = q11EdgeS002G004082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 1 4 q11EdgeS002G004082F02LogH2 q11EdgeS002G004082F02LogH1 q11EdgeS002G004082F02LogH2_exact hBridge32
theorem q11EdgeS002G004082F02LogH0_exact : hsum (q11EdgeS002G004082F02LogY ^ 2) 0 6 = q11EdgeS002G004082F02LogH0 := by
  have hBridge1 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt2 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge6 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge8 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F02LogH0 = N3.frac (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804) (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F02LogH1 = N3.frac (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071) (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245) := rfl
  have hInt19 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1183677927093481042729 : Int) * (169826531715732541527337136341392342679577420862825089336414655508381744396289791807054629071 : Int) * (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) = (201019917026753609309356102770748422240554023080298340344658473268491054998885016322989129651497003720823396574759 : Int) * 57827401385926988460841 * 503207633334878622868882161249488620393772544819190729292013003856990305268186030860707383245 := rfl
  have hBridge23 : ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH1) = N3.frac (201019917026753609309356102770748422240554023080298340344658473268491054998885016322989129651497003720823396574759) (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 + (201019917026753609309356102770748422240554023080298340344658473268491054998885016322989129651497003720823396574759 : Int) * 1) * (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) = (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804 : Int) * 1 * 29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH1)) = N3.frac (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804) (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804 : Int) * 29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 = (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804 : Int) * 29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F02LogY ^ 2) * q11EdgeS002G004082F02LogH1)) = q11EdgeS002G004082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 0 5 q11EdgeS002G004082F02LogH1 q11EdgeS002G004082F02LogH0 q11EdgeS002G004082F02LogH1_exact hBridge32
theorem q11EdgeS002G004082F02LogP0_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F02LogP0 := by
  have hBridge1 : q11EdgeS002G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082F02LogP1_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F02LogP1 := by
  have hBridge1 : q11EdgeS002G004082F02LogP1 = N3.frac (1183677927093481042729) (57827401385926988460841) := rfl
  have hBridge2 : q11EdgeS002G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt4 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge8 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge10 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1183677927093481042729 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 1 * 57827401385926988460841 := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogP0 * (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1183677927093481042729 : Int) * 57827401385926988460841 = (1183677927093481042729 : Int) * 57827401385926988460841 := rfl
  have hBridge19 : (q11EdgeS002G004082F02LogP0 * (q11EdgeS002G004082F02LogY ^ 2)) = q11EdgeS002G004082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 0 q11EdgeS002G004082F02LogP0 q11EdgeS002G004082F02LogP1 q11EdgeS002G004082F02LogP0_exact hBridge19
theorem q11EdgeS002G004082F02LogP2_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F02LogP2 := by
  have hBridge1 : q11EdgeS002G004082F02LogP2 = N3.frac (1401093435088320222751260990915701123767441) (3344008351049110585834491030936102366190427281) := rfl
  have hBridge2 : q11EdgeS002G004082F02LogP1 = N3.frac (1183677927093481042729) (57827401385926988460841) := rfl
  have hBridge3 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt4 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge8 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge10 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge9.trans hBridge8
  have hInt11 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3344008351049110585834491030936102366190427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183677927093481042729 : Int) * (1183677927093481042729 : Int) * (3344008351049110585834491030936102366190427281 : Int) = (1401093435088320222751260990915701123767441 : Int) * 57827401385926988460841 * 57827401385926988460841 := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogP1 * (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (1401093435088320222751260990915701123767441) (3344008351049110585834491030936102366190427281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3344008351049110585834491030936102366190427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3344008351049110585834491030936102366190427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1401093435088320222751260990915701123767441 : Int) * 3344008351049110585834491030936102366190427281 = (1401093435088320222751260990915701123767441 : Int) * 3344008351049110585834491030936102366190427281 := rfl
  have hBridge19 : (q11EdgeS002G004082F02LogP1 * (q11EdgeS002G004082F02LogY ^ 2)) = q11EdgeS002G004082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 1 q11EdgeS002G004082F02LogP1 q11EdgeS002G004082F02LogP2 q11EdgeS002G004082F02LogP1_exact hBridge19
theorem q11EdgeS002G004082F02LogP3_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F02LogP3 := by
  have hBridge1 : q11EdgeS002G004082F02LogP3 = N3.frac (1658443372909627618451203496994908364563036530562704469579986489) (193375313154008760848682073452689158475480168570895666526922326603321) := rfl
  have hBridge2 : q11EdgeS002G004082F02LogP2 = N3.frac (1401093435088320222751260990915701123767441) (3344008351049110585834491030936102366190427281) := rfl
  have hBridge3 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt4 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge8 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge10 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge9.trans hBridge8
  have hInt11 : (3344008351049110585834491030936102366190427281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193375313154008760848682073452689158475480168570895666526922326603321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1401093435088320222751260990915701123767441 : Int) * (1183677927093481042729 : Int) * (193375313154008760848682073452689158475480168570895666526922326603321 : Int) = (1658443372909627618451203496994908364563036530562704469579986489 : Int) * 3344008351049110585834491030936102366190427281 * 57827401385926988460841 := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogP2 * (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (1658443372909627618451203496994908364563036530562704469579986489) (193375313154008760848682073452689158475480168570895666526922326603321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193375313154008760848682073452689158475480168570895666526922326603321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193375313154008760848682073452689158475480168570895666526922326603321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1658443372909627618451203496994908364563036530562704469579986489 : Int) * 193375313154008760848682073452689158475480168570895666526922326603321 = (1658443372909627618451203496994908364563036530562704469579986489 : Int) * 193375313154008760848682073452689158475480168570895666526922326603321 := rfl
  have hBridge19 : (q11EdgeS002G004082F02LogP2 * (q11EdgeS002G004082F02LogY ^ 2)) = q11EdgeS002G004082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 2 q11EdgeS002G004082F02LogP2 q11EdgeS002G004082F02LogP3 q11EdgeS002G004082F02LogP2_exact hBridge19
theorem q11EdgeS002G004082F02LogP4_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F02LogP4 := by
  have hBridge1 : q11EdgeS002G004082F02LogP4 = N3.frac (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481) (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961) := rfl
  have hBridge2 : q11EdgeS002G004082F02LogP3 = N3.frac (1658443372909627618451203496994908364563036530562704469579986489) (193375313154008760848682073452689158475480168570895666526922326603321) := rfl
  have hBridge3 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt4 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge8 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge10 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge9.trans hBridge8
  have hInt11 : (193375313154008760848682073452689158475480168570895666526922326603321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1658443372909627618451203496994908364563036530562704469579986489 : Int) * (1183677927093481042729 : Int) * (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 : Int) = (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481 : Int) * 193375313154008760848682073452689158475480168570895666526922326603321 * 57827401385926988460841 := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogP3 * (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481) (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481 : Int) * 11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 = (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481 : Int) * 11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 := rfl
  have hBridge19 : (q11EdgeS002G004082F02LogP3 * (q11EdgeS002G004082F02LogY ^ 2)) = q11EdgeS002G004082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 3 q11EdgeS002G004082F02LogP3 q11EdgeS002G004082F02LogP4 q11EdgeS002G004082F02LogP3_exact hBridge19
theorem q11EdgeS002G004082F02LogP5_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F02LogP5 := by
  have hBridge1 : q11EdgeS002G004082F02LogP5 = N3.frac (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649) (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201) := rfl
  have hBridge2 : q11EdgeS002G004082F02LogP4 = N3.frac (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481) (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961) := rfl
  have hBridge3 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt4 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge8 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge10 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge9.trans hBridge8
  have hInt11 : (11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1963062813847588993556859286433999325424990593244890897393593058922134300661451688481 : Int) * (1183677927093481042729 : Int) * (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 : Int) = (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649 : Int) * 11182391851886191619308492472210858230972723218204238428711400085710895672626356241349052961 * 57827401385926988460841 := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogP4 * (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649) (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649 : Int) * 646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 = (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649 : Int) * 646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 := rfl
  have hBridge19 : (q11EdgeS002G004082F02LogP4 * (q11EdgeS002G004082F02LogY ^ 2)) = q11EdgeS002G004082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 4 q11EdgeS002G004082F02LogP4 q11EdgeS002G004082F02LogP5 q11EdgeS002G004082F02LogP4_exact hBridge19
theorem q11EdgeS002G004082F02LogP6_exact : (q11EdgeS002G004082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F02LogP6 := by
  have hBridge1 : q11EdgeS002G004082F02LogP6 = N3.frac (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121) (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041) := rfl
  have hBridge2 : q11EdgeS002G004082F02LogP5 = N3.frac (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649) (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201) := rfl
  have hBridge3 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hInt4 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge8 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge10 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge9.trans hBridge8
  have hInt11 : (646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2323634122249410192622396996397214412484628400385023382499566639806734410894479714675849557141061558104649 : Int) * (1183677927093481042729 : Int) * (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 : Int) = (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121 : Int) * 646648662073742220320076230741672230131365482961542495295633292254741132197267158155363052853628063510750383600201 * 57827401385926988460841 := rfl
  have hBridge15 : (q11EdgeS002G004082F02LogP5 * (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121) (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121 : Int) * 37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 = (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121 : Int) * 37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 := rfl
  have hBridge19 : (q11EdgeS002G004082F02LogP5 * (q11EdgeS002G004082F02LogY ^ 2)) = q11EdgeS002G004082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02LogY ^ 2) 5 q11EdgeS002G004082F02LogP5 q11EdgeS002G004082F02LogP6 q11EdgeS002G004082F02LogP5_exact hBridge19
def q11EdgeS002G004082F02LogPositive : QI := ⟨((1746914145383 : Rat) / 549755813888), ((13647766761 : Rat) / 4294967296)⟩
theorem q11EdgeS002G004082F02LogPositive_exact : logPos q11EdgeS002G004082F02LogArgument q11EdgeS002G004082F02LogK = q11EdgeS002G004082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082F02LogArgument q11EdgeS002G004082F02LogK q11EdgeS002G004082F02LogDown q11EdgeS002G004082F02LogUp q11EdgeS002G004082F02LogY q11EdgeS002G004082F02LogH0 q11EdgeS002G004082F02LogP6 q11EdgeS002G004082F02LogPositive
    q11EdgeS002G004082F02LogDown_exact q11EdgeS002G004082F02LogUp_exact q11EdgeS002G004082F02LogY_exact q11EdgeS002G004082F02LogH0_exact q11EdgeS002G004082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02LogDown = N3.frac (103034332749) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G004082F02LogUp = N3.frac (824274661993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082F02LogY = N3.frac (-34404620723) (240473286221) := rfl
  have hBridge7 : q11EdgeS002G004082F02LogH0 = N3.frac (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804) (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045) := rfl
  have hBridge8 : q11EdgeS002G004082F02LogP6 = N3.frac (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121) (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103034332749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103034332748 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240473286221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240473286220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34404620723 : Int) * 1 < (0 : Int) * 240473286221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34404620722 rfl
  have hBridge16 : q11EdgeS002G004082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082F02LogY) = N3.frac (34404620723) (240473286221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34404620723) (240473286221))
  have hInt18 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34404620723 : Int) * (29300209710345153523712786486145998778152000756349710628648156624731842003875907133314326508064759861704590658583804 : Int) * (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) = (-1008062602188786696404545405841332981966341004865820928129441726886998865724510880879249601452153063764020373876544560930570292 : Int) * 240473286221 * 29099189793318399914403430383375250355911446733269412288303498151463350948877022116991337378413262857983767262009045 := rfl
  have hBridge22 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0) = N3.frac (-1008062602188786696404545405841332981966341004865820928129441726886998865724510880879249601452153063764020373876544560930570292) (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1008062602188786696404545405841332981966341004865820928129441726886998865724510880879249601452153063764020373876544560930570292 : Int) * (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) = (-2016125204377573392809090811682665963932682009731641856258883453773997731449021761758499202904306127528040747753089121861140584 : Int) * 1 * 6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) = N3.frac (-2016125204377573392809090811682665963932682009731641856258883453773997731449021761758499202904306127528040747753089121861140584) (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8992260887481857760540010858935485733854643674813504907759512363894391391127246308704639252851386461860673951043501618324856121109460871986597344061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34404620723 : Int) * (2750434421147862174444509094278063638526937123883120657795694409475897168006900256177842582078436612512180279976223009422547121 : Int) * (8992260887481857760540010858935485733854643674813504907759512363894391391127246308704639252851386461860673951043501618324856121109460871986597344061 : Int) = (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * 240473286221 * 37394011737410953691430781600952061677421574569839482826483215517093240709696294963348893839090637799250778306448058486628885653288229041 := rfl
  have hBridge32 : ((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) = N3.frac (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483) (8992260887481857760540010858935485733854643674813504907759512363894391391127246308704639252851386461860673951043501618324856121109460871986597344061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240473286221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34404620723 : Int) * (-34404620723 : Int) * (57827401385926988460841 : Int) = (1183677927093481042729 : Int) * 240473286221 * 240473286221 := rfl
  have hBridge37 : (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) = N3.frac (1183677927093481042729) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082F02LogY ^ 2) = (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogY) := pow_two q11EdgeS002G004082F02LogY
  have hBridge39 : (q11EdgeS002G004082F02LogY ^ 2) = N3.frac (1183677927093481042729) (57827401385926988460841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57827401385926988460841 - (1183677927093481042729 : Int) * 1) * (57827401385926988460841 : Int) = (56643723458833507418112 : Int) * 1 * 57827401385926988460841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2)) = N3.frac (56643723458833507418112) (57827401385926988460841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8992260887481857760540010858935485733854643674813504907759512363894391391127246308704639252851386461860673951043501618324856121109460871986597344061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57827401385926988460841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8808196923477266576234471097700877447527810067531151814400471459450673432744715787273172158269722803608487669912068728088422353336353488483649585152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56643723458833507418112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * 57827401385926988460841 * (8808196923477266576234471097700877447527810067531151814400471459450673432744715787273172158269722803608487669912068728088422353336353488483649585152 : Int) = (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * 8992260887481857760540010858935485733854643674813504907759512363894391391127246308704639252851386461860673951043501618324856121109460871986597344061 * (56643723458833507418112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))) = N3.frac (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483) (8808196923477266576234471097700877447527810067531151814400471459450673432744715787273172158269722803608487669912068728088422353336353488483649585152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8808196923477266576234471097700877447527810067531151814400471459450673432744715787273172158269722803608487669912068728088422353336353488483649585152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * (4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 : Int) = (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * 1 * 8808196923477266576234471097700877447527810067531151814400471459450673432744715787273172158269722803608487669912068728088422353336353488483649585152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2)))) = N3.frac (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483) (4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G004082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G004082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824274661993 : Int) * 137438953472 - (103034332749 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G004082F02LogUp - q11EdgeS002G004082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824274661992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103034332749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (824274661992 : Int) = (1 : Int) * 1099511627776 * (103034332749 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082F02LogUp - q11EdgeS002G004082F02LogDown) / q11EdgeS002G004082F02LogDown) = N3.frac (1) (824274661992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2016125204377573392809090811682665963932682009731641856258883453773997731449021761758499202904306127528040747753089121861140584 : Int) * 4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 - (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * 6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945) * (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) = (-19033473090610657061757514600210250942738349301627858898146493947034484908429248897326909514679749003851780708428222737334414677423947850197892136813 : Int) * 6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 * 4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) = N3.frac (-19033473090610657061757514600210250942738349301627858898146493947034484908429248897326909514679749003851780708428222737334414677423947850197892136813) (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19033473090610657061757514600210250942738349301627858898146493947034484908429248897326909514679749003851780708428222737334414677423947850197892136813 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640) * (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 : Int) = (4003871141130042661309712249340246294987157581932383533713199242736343376037543541003529790766796971892585180412967705465389517735094806858037103742167843196397063 : Int) * 66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogK : Rat) * L2.lo)) = N3.frac (4003871141130042661309712249340246294987157581932383533713199242736343376037543541003529790766796971892585180412967705465389517735094806858037103742167843196397063) (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2016125204377573392809090811682665963932682009731641856258883453773997731449021761758499202904306127528040747753089121861140584 : Int) * 4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 + (94627653083076248414041398598561028982376642166067231213107139380429699275427213160690211672807608690278478750381904097248388942600588483 : Int) * 6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945) * (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) = (-19033473087771827469265227147789008984781518432156559633164477010641270727016357919064093119859042653667552447719868374822957554506496181919874482323 : Int) * 6997577795967857416002078015045644338884625449619690824309661681492390802721076078069405220776748346070438939768950577775868945 * 4404098461738633288117235548850438723763905033765575907200235729725336716372357893636586079134861401804243834956034364044211176668176744241824792576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) = N3.frac (-19033473087771827469265227147789008984781518432156559633164477010641270727016357919064093119859042653667552447719868374822957554506496181919874482323) (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824274661992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19033473087771827469265227147789008984781518432156559633164477010641270727016357919064093119859042653667552447719868374822957554506496181919874482323 : Int) * 824274661992 + (1 : Int) * 66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640) * (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) = (-19033473087691682488505499925738555672401087396469207613368941363366493983819466753809324561018413218357131664083616040533164070432395751155189088403 : Int) * 66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 * 824274661992 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogUp - q11EdgeS002G004082F02LogDown) / q11EdgeS002G004082F02LogDown)) = N3.frac (-19033473087691682488505499925738555672401087396469207613368941363366493983819466753809324561018413218357131664083616040533164070432395751155189088403) (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19033473087691682488505499925738555672401087396469207613368941363366493983819466753809324561018413218357131664083616040533164070432395751155189088403 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640) * (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 : Int) = (4003871141185717682931079170938720659591078605707912139919327276587974714493693592563874204665060190343463190214445544018561989632472863886731616808652547325008377 : Int) * 66061476926079499321758533232756580856458575506483638608003535945880050745585368404548791187022921027063657524340515460663167650022651163627371888640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogUp - q11EdgeS002G004082F02LogDown) / q11EdgeS002G004082F02LogDown)) + ((q11EdgeS002G004082F02LogK : Rat) * L2.hi)) = N3.frac (4003871141185717682931079170938720659591078605707912139919327276587974714493693592563874204665060190343463190214445544018561989632472863886731616808652547325008377) (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493828290766 : Int) * 1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 ≤ (4003871141130042661309712249340246294987157581932383533713199242736343376037543541003529790766796971892585180412967705465389517735094806858037103742167843196397063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1091424993837565730884721149567617588643751954733590949753109721722384019114423139410217961101627660696046999708121480666728859898252930577741483873661597555621888 rfl
  have hInt115 : (4003871141130042661309712249340246294987157581932383533713199242736343376037543541003529790766796971892585180412967705465389517735094806858037103742167843196397063 : Int) * 1099511627776 < ((3493828290766 : Int)+1) * 1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168597683127756750685685444379918514728031788294737728530649127343016118702680597553984751663549513434653255196444625379245254520208891238271316126338402444378111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogK : Rat) * L2.lo))) = N3.frac (3493828290766) 1099511627776 := root129_rdn_cert (3493828290766 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493828290816 : Int)-1) * 1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 < (4003871141185717682931079170938720659591078605707912139919327276587974714493693592563874204665060190343463190214445544018561989632472863886731616808652547325008377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565647471909902842835518550002870887006203590897816000322529936492907255296955244632354013841503781517915387373175589173759963477685663563412630528835108105879551 rfl
  have hInt119 : (4003871141185717682931079170938720659591078605707912139919327276587974714493693592563874204665060190343463190214445544018561989632472863886731616808652547325008377 : Int) * 1099511627776 ≤ (3493828290816 : Int) * 1260022676965322481570406593947536103371783743028328678283758849065400137817103736964202712765177174130700254904566106045974114418461821816012800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694375205055419638734888043944665216365580152130512677961228912572492882520148492331848698923673392612784867531390516872214150940776158252600169471164891894120448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogUp - q11EdgeS002G004082F02LogDown) / q11EdgeS002G004082F02LogDown)) + ((q11EdgeS002G004082F02LogK : Rat) * L2.hi))) = N3.frac (3493828290816) 1099511627776 := root129_rup_cert (3493828290816 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082F02LogPositive.lo = N3.frac (1746914145383) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G004082F02LogPositive.hi = N3.frac (13647766761) (4294967296) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493828290766 : Int) * 549755813888 = (1746914145383 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogK : Rat) * L2.lo))) = q11EdgeS002G004082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493828290816 : Int) * 4294967296 = (13647766761 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082F02LogY * q11EdgeS002G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F02LogY) * q11EdgeS002G004082F02LogP6) / ((1 : Rat) - (q11EdgeS002G004082F02LogY ^ 2))))) + ((q11EdgeS002G004082F02LogUp - q11EdgeS002G004082F02LogDown) / q11EdgeS002G004082F02LogDown)) + ((q11EdgeS002G004082F02LogK : Rat) * L2.hi))) = q11EdgeS002G004082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082F02LogValue : QI := ⟨((1746914145383 : Rat) / 549755813888), ((13647766761 : Rat) / 4294967296)⟩
theorem q11EdgeS002G004082F02LogValue_exact : logI q11EdgeS002G004082F02LogArgument = q11EdgeS002G004082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082F02LogArgument q11EdgeS002G004082F02LogK q11EdgeS002G004082F02LogPositive q11EdgeS002G004082F02LogValue q11EdgeS002G004082F02LogK_exact q11EdgeS002G004082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02LogArgument = N3.frac (967682958934920632095427544368241636718121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (967682958934920632095427544368241636718121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967682958934920632095427544368241636718120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F02LogPositive.lo = N3.frac (1746914145383) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G004082F02LogPositive.hi = N3.frac (13647766761) (4294967296) := rfl
  have hBridge11 : q11EdgeS002G004082F02LogValue.lo = N3.frac (1746914145383) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G004082F02LogValue.hi = N3.frac (13647766761) (4294967296) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746914145383 : Int) * 549755813888 = (1746914145383 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G004082F02LogPositive.lo = q11EdgeS002G004082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13647766761 : Int) * 4294967296 = (13647766761 : Int) * 4294967296 := rfl
  have hBridge20 : q11EdgeS002G004082F02LogPositive.hi = q11EdgeS002G004082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082F02AtanMagnitude : Rat := ((983259572907061325261 : Rat) / 29724925930000000000)
def q11EdgeS002G004082F02AtanReduced : Rat := ((29724925930000000000 : Rat) / 983259572907061325261)
def q11EdgeS002G004082F02AtanRatio : Rat := ((29724925930000000000 : Rat) / 983259572907061325261)
def q11EdgeS002G004082F02AtanDown : Rat := ((8309835621 : Rat) / 274877906944)
def q11EdgeS002G004082F02AtanUp : Rat := ((33239342485 : Rat) / 1099511627776)
def q11EdgeS002G004082F02AtanIndex : Nat := 0
theorem q11EdgeS002G004082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082F02AtanArgument = q11EdgeS002G004082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082F02AtanArgument = N3.frac (983259572907061325261) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (983259572907061325261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983259572907061325261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082F02AtanMagnitude = N3.frac (983259572907061325261) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (983259572907061325261 : Int) * 29724925930000000000 = (983259572907061325261 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082F02AtanArgument = q11EdgeS002G004082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082F02AtanMagnitude = q11EdgeS002G004082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G004082F02AtanMagnitude = N3.frac (983259572907061325261) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (983259572907061325261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953534646977061325260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (983259572907061325261 : Int) = (29724925930000000000 : Int) * 1 * (983259572907061325261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082F02AtanMagnitude) = N3.frac (29724925930000000000) (983259572907061325261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082F02AtanReduced = N3.frac (29724925930000000000) (983259572907061325261) := rfl
  have hInt14 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 983259572907061325261 = (29724925930000000000 : Int) * 983259572907061325261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082F02AtanMagnitude) = q11EdgeS002G004082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082F02AtanIndex_exact : atIdx q11EdgeS002G004082F02AtanReduced = q11EdgeS002G004082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G004082F02AtanReduced = N3.frac (29724925930000000000) (983259572907061325261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (983259572907061325261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983259572907061325260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 983259572907061325261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745460165467061325260 rfl
  have hBridge13 : q11EdgeS002G004082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082F02AtanIndex]
theorem q11EdgeS002G004082F02AtanRatio_exact : (q11EdgeS002G004082F02AtanReduced - (q11EdgeS002G004082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082F02AtanReduced * ((q11EdgeS002G004082F02AtanIndex : Rat) / 4)) = q11EdgeS002G004082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G004082F02AtanReduced = N3.frac (29724925930000000000) (983259572907061325261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 983259572907061325261) * (983259572907061325261 : Int) = (29724925930000000000 : Int) * 983259572907061325261 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082F02AtanReduced - ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (983259572907061325261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 983259572907061325261 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082F02AtanReduced * ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082F02AtanReduced * ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (983259572907061325261 : Int) = (29724925930000000000 : Int) * 983259572907061325261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F02AtanReduced - ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F02AtanReduced * ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (983259572907061325261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082F02AtanRatio = N3.frac (29724925930000000000) (983259572907061325261) := rfl
  have hInt35 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (983259572907061325261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 983259572907061325261 = (29724925930000000000 : Int) * 983259572907061325261 := rfl
  have hBridge38 : ((q11EdgeS002G004082F02AtanReduced - ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F02AtanReduced * ((q11EdgeS002G004082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082F02AtanDown_exact : rdn q11EdgeS002G004082F02AtanRatio = q11EdgeS002G004082F02AtanDown := by
  have hBridge1 : q11EdgeS002G004082F02AtanRatio = N3.frac (29724925930000000000) (983259572907061325261) := rfl
  have hInt2 : 0 < (983259572907061325261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33239342484 : Int) * 983259572907061325261 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285951739338700311676 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((33239342484 : Int)+1) * 983259572907061325261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697307833568361013584 rfl
  have hBridge5 : (rdn q11EdgeS002G004082F02AtanRatio) = N3.frac (33239342484) 1099511627776 := root129_rdn_cert (33239342484 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33239342484 : Int) * 274877906944 = (8309835621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082F02AtanRatio) = q11EdgeS002G004082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082F02AtanUp_exact : rup q11EdgeS002G004082F02AtanRatio = q11EdgeS002G004082F02AtanUp := by
  have hBridge1 : q11EdgeS002G004082F02AtanRatio = N3.frac (29724925930000000000) (983259572907061325261) := rfl
  have hInt2 : 0 < (983259572907061325261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33239342485 : Int)-1) * 983259572907061325261 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285951739338700311675 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (33239342485 : Int) * 983259572907061325261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697307833568361013585 rfl
  have hBridge5 : (rup q11EdgeS002G004082F02AtanRatio) = N3.frac (33239342485) 1099511627776 := root129_rup_cert (33239342485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F02AtanUp = N3.frac (33239342485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33239342485 : Int) * 1099511627776 = (33239342485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082F02AtanRatio) = q11EdgeS002G004082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082F02AtanH0 : Rat := ((947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G004082F02AtanH1 : Rat := ((12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G004082F02AtanH2 : Rat := ((33192987317462621976527162523583798736467527264553234449573499319365637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G004082F02AtanH3 : Rat := ((62754293032868509321546455892342617826694335895 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G004082F02AtanH4 : Rat := ((830515020672625193509727 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G004082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F02AtanP1 : Rat := ((69053368048040455641 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G004082F02AtanP2 : Rat := ((4768367638778134526839183154194888720881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G004082F02AtanP3 : Rat := ((329271845548912147866032874343368696821818991872414910939721 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G004082F02AtanP4 : Rat := ((22737329938546562036186300107494582091857828157331448853785868090874632325416161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G004082F02AtanP5 : Rat := ((1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G004082F02AtanP6 : Rat := ((108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G004082F02AtanH6_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 6 0 = q11EdgeS002G004082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082F02AtanH5_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 5 1 = q11EdgeS002G004082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-69053368048040455641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH6)) = q11EdgeS002G004082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F02AtanDown ^ 2) 5 0 q11EdgeS002G004082F02AtanH6 q11EdgeS002G004082F02AtanH5 q11EdgeS002G004082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_85953eb543be7ebe : q11EdgeS002G004082F02AtanH4 = N3.frac (830515020672625193509727) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanH4_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 4 2 = q11EdgeS002G004082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH4 = N3.frac (830515020672625193509727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_85953eb543be7ebe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69053368048040455641 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-69053368048040455641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH5) = N3.frac (-69053368048040455641) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-69053368048040455641 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830515020672625193509727 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH5)) = N3.frac (830515020672625193509727) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830515020672625193509727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830515020672625193509727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH5)) = q11EdgeS002G004082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F02AtanDown ^ 2) 4 1 q11EdgeS002G004082F02AtanH5 q11EdgeS002G004082F02AtanH4 q11EdgeS002G004082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6333f4e03db10dd2 : q11EdgeS002G004082F02AtanH3 = N3.frac (62754293032868509321546455892342617826694335895) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanH3_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 3 3 = q11EdgeS002G004082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH3 = N3.frac (62754293032868509321546455892342617826694335895) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6333f4e03db10dd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F02AtanH4 = N3.frac (830515020672625193509727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_85953eb543be7ebe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69053368048040455641 : Int) * (830515020672625193509727 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-6372206599103635002589537633595453449502223 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH4) = N3.frac (-6372206599103635002589537633595453449502223) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-6372206599103635002589537633595453449502223 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62754293032868509321546455892342617826694335895 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH4)) = N3.frac (62754293032868509321546455892342617826694335895) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62754293032868509321546455892342617826694335895 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62754293032868509321546455892342617826694335895 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH4)) = q11EdgeS002G004082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F02AtanDown ^ 2) 3 2 q11EdgeS002G004082F02AtanH4 q11EdgeS002G004082F02AtanH3 q11EdgeS002G004082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_795d3305805dd28a : q11EdgeS002G004082F02AtanH2 = N3.frac (33192987317462621976527162523583798736467527264553234449573499319365637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanH2_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 2 4 = q11EdgeS002G004082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH2 = N3.frac (33192987317462621976527162523583798736467527264553234449573499319365637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_795d3305805dd28a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F02AtanH3 = N3.frac (62754293032868509321546455892342617826694335895) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6333f4e03db10dd2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-69053368048040455641 : Int) * (62754293032868509321546455892342617826694335895 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-4333395293393250100520012724877250690686932803350169429229701533695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH3) = N3.frac (-4333395293393250100520012724877250690686932803350169429229701533695) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-4333395293393250100520012724877250690686932803350169429229701533695 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33192987317462621976527162523583798736467527264553234449573499319365637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH3)) = N3.frac (33192987317462621976527162523583798736467527264553234449573499319365637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33192987317462621976527162523583798736467527264553234449573499319365637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33192987317462621976527162523583798736467527264553234449573499319365637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH3)) = q11EdgeS002G004082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F02AtanDown ^ 2) 2 3 q11EdgeS002G004082F02AtanH3 q11EdgeS002G004082F02AtanH2 q11EdgeS002G004082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2f477dfbb2ba898 : q11EdgeS002G004082F02AtanH1 = N3.frac (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanH1_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 1 5 = q11EdgeS002G004082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH1 = N3.frac (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2f477dfbb2ba898
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F02AtanH2 = N3.frac (33192987317462621976527162523583798736467527264553234449573499319365637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_795d3305805dd28a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-69053368048040455641 : Int) * (33192987317462621976527162523583798736467527264553234449573499319365637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2292087569846685496406856191475745627433052279794767946626404022805713603736544576558208317 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH2) = N3.frac (-2292087569846685496406856191475745627433052279794767946626404022805713603736544576558208317) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2292087569846685496406856191475745627433052279794767946626404022805713603736544576558208317 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH2)) = N3.frac (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH2)) = q11EdgeS002G004082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F02AtanDown ^ 2) 1 4 q11EdgeS002G004082F02AtanH2 q11EdgeS002G004082F02AtanH1 q11EdgeS002G004082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0672861b4c6c5082 : q11EdgeS002G004082F02AtanH0 = N3.frac (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanH0_exact : hsum (-q11EdgeS002G004082F02AtanDown ^ 2) 0 6 = q11EdgeS002G004082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge8 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (-69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F02AtanH0 = N3.frac (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0672861b4c6c5082
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F02AtanH1 = N3.frac (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2f477dfbb2ba898
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-69053368048040455641 : Int) * (12541265351510894234924404872027342235194746148142783000078745955954571665730944476360053211209 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-288672204035339745804860922876741824890599724607761700791563551574871574373345212610786990950268637116495189493323 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH1) = N3.frac (-288672204035339745804860922876741824890599724607761700791563551574871574373345212610786990950268637116495189493323) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-288672204035339745804860922876741824890599724607761700791563551574871574373345212610786990950268637116495189493323 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH1)) = N3.frac (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F02AtanDown ^ 2)) * q11EdgeS002G004082F02AtanH1)) = q11EdgeS002G004082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F02AtanDown ^ 2) 0 5 q11EdgeS002G004082F02AtanH1 q11EdgeS002G004082F02AtanH0 q11EdgeS002G004082F02AtanH1_exact hBridge33
theorem q11EdgeS002G004082F02AtanP0_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7be1559919e047fc : q11EdgeS002G004082F02AtanP1 = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanP1_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP1 = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7be1559919e047fc
  have hBridge2 : q11EdgeS002G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge10 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (69053368048040455641 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02AtanP0 * (q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69053368048040455641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (69053368048040455641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F02AtanP0 * (q11EdgeS002G004082F02AtanDown ^ 2)) = q11EdgeS002G004082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02AtanDown ^ 2) 0 q11EdgeS002G004082F02AtanP0 q11EdgeS002G004082F02AtanP1 q11EdgeS002G004082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec8acc2ff60a2e09 : q11EdgeS002G004082F02AtanP2 = N3.frac (4768367638778134526839183154194888720881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanP2_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP2 = N3.frac (4768367638778134526839183154194888720881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ec8acc2ff60a2e09
  have hBridge2 : q11EdgeS002G004082F02AtanP1 = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7be1559919e047fc
  have hBridge3 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge10 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69053368048040455641 : Int) * (69053368048040455641 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4768367638778134526839183154194888720881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02AtanP1 * (q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (4768367638778134526839183154194888720881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4768367638778134526839183154194888720881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4768367638778134526839183154194888720881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F02AtanP1 * (q11EdgeS002G004082F02AtanDown ^ 2)) = q11EdgeS002G004082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02AtanDown ^ 2) 1 q11EdgeS002G004082F02AtanP1 q11EdgeS002G004082F02AtanP2 q11EdgeS002G004082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c9f40654d27528a0 : q11EdgeS002G004082F02AtanP3 = N3.frac (329271845548912147866032874343368696821818991872414910939721) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanP3_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP3 = N3.frac (329271845548912147866032874343368696821818991872414910939721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c9f40654d27528a0
  have hBridge2 : q11EdgeS002G004082F02AtanP2 = N3.frac (4768367638778134526839183154194888720881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ec8acc2ff60a2e09
  have hBridge3 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge10 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4768367638778134526839183154194888720881 : Int) * (69053368048040455641 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (329271845548912147866032874343368696821818991872414910939721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02AtanP2 * (q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (329271845548912147866032874343368696821818991872414910939721) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329271845548912147866032874343368696821818991872414910939721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (329271845548912147866032874343368696821818991872414910939721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F02AtanP2 * (q11EdgeS002G004082F02AtanDown ^ 2)) = q11EdgeS002G004082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02AtanDown ^ 2) 2 q11EdgeS002G004082F02AtanP2 q11EdgeS002G004082F02AtanP3 q11EdgeS002G004082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3232b219560b571f : q11EdgeS002G004082F02AtanP4 = N3.frac (22737329938546562036186300107494582091857828157331448853785868090874632325416161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanP4_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP4 = N3.frac (22737329938546562036186300107494582091857828157331448853785868090874632325416161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3232b219560b571f
  have hBridge2 : q11EdgeS002G004082F02AtanP3 = N3.frac (329271845548912147866032874343368696821818991872414910939721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c9f40654d27528a0
  have hBridge3 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge10 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329271845548912147866032874343368696821818991872414910939721 : Int) * (69053368048040455641 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (22737329938546562036186300107494582091857828157331448853785868090874632325416161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02AtanP3 * (q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (22737329938546562036186300107494582091857828157331448853785868090874632325416161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22737329938546562036186300107494582091857828157331448853785868090874632325416161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (22737329938546562036186300107494582091857828157331448853785868090874632325416161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F02AtanP3 * (q11EdgeS002G004082F02AtanDown ^ 2)) = q11EdgeS002G004082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02AtanDown ^ 2) 3 q11EdgeS002G004082F02AtanP3 q11EdgeS002G004082F02AtanP4 q11EdgeS002G004082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_10fda709b7916d52 : q11EdgeS002G004082F02AtanP5 = N3.frac (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanP5_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP5 = N3.frac (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_10fda709b7916d52
  have hBridge2 : q11EdgeS002G004082F02AtanP4 = N3.frac (22737329938546562036186300107494582091857828157331448853785868090874632325416161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3232b219560b571f
  have hBridge3 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge10 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22737329938546562036186300107494582091857828157331448853785868090874632325416161 : Int) * (69053368048040455641 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02AtanP4 * (q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F02AtanP4 * (q11EdgeS002G004082F02AtanDown ^ 2)) = q11EdgeS002G004082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02AtanDown ^ 2) 4 q11EdgeS002G004082F02AtanP4 q11EdgeS002G004082F02AtanP5 q11EdgeS002G004082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a4aeb3eb0eca4e4 : q11EdgeS002G004082F02AtanP6 = N3.frac (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanP6_exact : (q11EdgeS002G004082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G004082F02AtanP6 = N3.frac (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5a4aeb3eb0eca4e4
  have hBridge2 : q11EdgeS002G004082F02AtanP5 = N3.frac (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_10fda709b7916d52
  have hBridge3 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8309835621 : Int) * (8309835621 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (69053368048040455641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F02AtanDown ^ 2) = (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanDown) := pow_two q11EdgeS002G004082F02AtanDown
  have hBridge10 : (q11EdgeS002G004082F02AtanDown ^ 2) = N3.frac (69053368048040455641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1570089212676184823727129267393725522321275414060699416544535980073183718763998049801587759385014201 : Int) * (69053368048040455641 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F02AtanP5 * (q11EdgeS002G004082F02AtanDown ^ 2)) = N3.frac (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F02AtanP5 * (q11EdgeS002G004082F02AtanDown ^ 2)) = q11EdgeS002G004082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F02AtanDown ^ 2) 5 q11EdgeS002G004082F02AtanP5 q11EdgeS002G004082F02AtanP6 q11EdgeS002G004082F02AtanP5_exact hBridge19
def q11EdgeS002G004082F02AtanSeries : QI := ⟨((7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Rat) / (5005 * 2 ^ 494)), ((7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G004082F02AtanShifted : QI := ⟨((7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Rat) / (5005 * 2 ^ 494)), ((7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G004082F02AtanPositive : QI := ⟨((7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G004082F02AtanValue : QI := ⟨((423469901027 : Rat) / 274877906944), ((846939802055 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dd0fb3ae7198d9d6 : q11EdgeS002G004082F02AtanSeries.lo = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abad34f222cf1e37 : q11EdgeS002G004082F02AtanSeries.hi = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanSeries_exact : atser q11EdgeS002G004082F02AtanRatio = q11EdgeS002G004082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082F02AtanRatio q11EdgeS002G004082F02AtanDown q11EdgeS002G004082F02AtanUp q11EdgeS002G004082F02AtanH0 q11EdgeS002G004082F02AtanP6 q11EdgeS002G004082F02AtanSeries
    q11EdgeS002G004082F02AtanDown_exact q11EdgeS002G004082F02AtanUp_exact q11EdgeS002G004082F02AtanH0_exact q11EdgeS002G004082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02AtanDown = N3.frac (8309835621) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G004082F02AtanUp = N3.frac (33239342485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082F02AtanH0 = N3.frac (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0672861b4c6c5082
  have hBridge7 : q11EdgeS002G004082F02AtanP6 = N3.frac (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5a4aeb3eb0eca4e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8309835621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8309835621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8309835621 : Int) * (947822101896706816299659541486828965359840626470967048746714246488087808552278285124544994767218013969792990827264437 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (7876245864712345964680414268019778638681778720731397503992689452174886223683550534432738418933886855559061413172528276569110377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanH0) = N3.frac (7876245864712345964680414268019778638681778720731397503992689452174886223683550534432738418933886855559061413172528276569110377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8309835621 : Int) * (108419948271186656642827460806289887242344344033290638027762069423176584515053104859156634192412524912983324163295557841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) = N3.frac (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) / (13 : Rat)) = N3.frac (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7876245864712345964680414268019778638681778720731397503992689452174886223683550534432738418933886855559061413172528276569110377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanH0) - ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) / (13 : Rat))) = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7876245864712345964680414268019778638681778720731397503992689452174886223683550534432738418933886855559061413172528276569110377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (900951948170884247310463907965089085858506489595717353728914431405387704976305301465267986830576167448458752511143447298207654261 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7736460052330511564400494207430381487706812572612634175298243940684861353628622781958842925615395277046229143686133447520015831602510129093715380556021 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanH0) + ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) / (13 : Rat))) = N3.frac (7736460052330511564400494207430381487706812572612634175298243940684861353628622781958842925615395277046229143686133447520015831602510129093715380556021) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33239342485 : Int) * 274877906944 - (8309835621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G004082F02AtanUp - q11EdgeS002G004082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((7736460052330511564400494207430381487706812572612634175298243940684861353628622781958842925615395277046229143686133447520015831602510129093715380556021 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanH0) + ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F02AtanUp - q11EdgeS002G004082F02AtanDown)) = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082F02AtanSeries.lo = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd0fb3ae7198d9d6
  have hBridge52 : q11EdgeS002G004082F02AtanSeries.hi = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abad34f222cf1e37
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanH0) - ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) / (13 : Rat))) = q11EdgeS002G004082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanH0) + ((q11EdgeS002G004082F02AtanDown * q11EdgeS002G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F02AtanUp - q11EdgeS002G004082F02AtanDown)) = q11EdgeS002G004082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_df7793c1f1e5411b : q11EdgeS002G004082F02AtanShifted.lo = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e08bf7e025c663e : q11EdgeS002G004082F02AtanShifted.hi = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanShifted_exact : atanS q11EdgeS002G004082F02AtanReduced = q11EdgeS002G004082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082F02AtanReduced q11EdgeS002G004082F02AtanRatio q11EdgeS002G004082F02AtanIndex q11EdgeS002G004082F02AtanSeries q11EdgeS002G004082F02AtanShifted
    q11EdgeS002G004082F02AtanIndex_exact q11EdgeS002G004082F02AtanRatio_exact q11EdgeS002G004082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02AtanSeries.lo = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd0fb3ae7198d9d6
  have hBridge5 : q11EdgeS002G004082F02AtanSeries.hi = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abad34f222cf1e37
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082F02AtanSeries.lo) = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082F02AtanSeries.hi) = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082F02AtanShifted.lo = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df7793c1f1e5411b
  have hBridge17 : q11EdgeS002G004082F02AtanShifted.hi = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e08bf7e025c663e
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082F02AtanSeries.lo) = q11EdgeS002G004082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082F02AtanSeries.hi) = q11EdgeS002G004082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e27842365a336e49 : q11EdgeS002G004082F02AtanPositive.lo = N3.frac (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8abbadb948ae041d : q11EdgeS002G004082F02AtanPositive.hi = N3.frac (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F02AtanPositive_exact : atanP q11EdgeS002G004082F02AtanMagnitude = q11EdgeS002G004082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082F02AtanMagnitude q11EdgeS002G004082F02AtanReduced q11EdgeS002G004082F02AtanShifted q11EdgeS002G004082F02AtanPositive
    q11EdgeS002G004082F02AtanReduced_exact q11EdgeS002G004082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02AtanMagnitude = N3.frac (983259572907061325261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (983259572907061325261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953534646977061325260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082F02AtanShifted.lo = N3.frac (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df7793c1f1e5411b
  have hBridge24 : q11EdgeS002G004082F02AtanShifted.hi = N3.frac (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e08bf7e025c663e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7736460052563332544566863006611140889849498185056792575953605661754228294230165158727326548415240794410861889006556898440935013718179932687393227165941 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F02AtanShifted.hi) = N3.frac (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7736460052330511563706761207338800617277755363479515579187193943696158991257358669776694392783640194917972793826589798584702592168929674674095486775051 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F02AtanShifted.lo) = N3.frac (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082F02AtanPositive.lo = N3.frac (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e27842365a336e49
  have hBridge46 : q11EdgeS002G004082F02AtanPositive.hi = N3.frac (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8abbadb948ae041d
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F02AtanShifted.hi) = q11EdgeS002G004082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F02AtanShifted.lo) = q11EdgeS002G004082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082F02AtanValue_exact : atanI q11EdgeS002G004082F02AtanArgument = q11EdgeS002G004082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082F02AtanArgument q11EdgeS002G004082F02AtanMagnitude q11EdgeS002G004082F02AtanPositive q11EdgeS002G004082F02AtanValue
    q11EdgeS002G004082F02AtanMagnitude_exact q11EdgeS002G004082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02AtanArgument = N3.frac (983259572907061325261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (983259572907061325261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983259572907061325261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F02AtanPositive.lo = N3.frac (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e27842365a336e49
  have hBridge10 : q11EdgeS002G004082F02AtanPositive.hi = N3.frac (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8abbadb948ae041d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1693879604108 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2737805411971267423595173827398584388919645219457599341172220243863074951848014580069303792544520305654020079224794519902651265027104430889517617965709442032894738432 rfl
  have hInt13 : (7522024339911953931187893721356854419467880235272200672332728783473562401015574448461635887129826506551309155487708057648616154548050606013771534659417716179783119007 : Int) * 1099511627776 < ((1693879604108 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2144804430007339175800105589824789786165271563054332099468429938300983033399775085150112471778222605488146730232280526219760334433782402847351860434290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G004082F02AtanPositive.lo) = N3.frac (1693879604108) 1099511627776 := root129_rdn_cert (1693879604108 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1693879604110 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2737805453362334385420843276566164277807128467386096946846703152581857716089157767528353180056243256790577565980138607038117510306466699104522625398469607343075098623 rfl
  have hInt17 : (7522024339916394639007642574538464147727226604998875347254143581124717435243863272358117343354580786136044410774393776519822144340827967671944355832512746356768247649 : Int) * 1099511627776 ≤ (1693879604110 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2144804388616272213974436140657209897277788315125834493793947029582200269158631897691063084266499654351589243476936439084294089154420134632346853001530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G004082F02AtanPositive.hi) = N3.frac (1693879604110) 1099511627776 := root129_rup_cert (1693879604110 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082F02AtanValue.lo = N3.frac (423469901027) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G004082F02AtanValue.hi = N3.frac (846939802055) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693879604108 : Int) * 274877906944 = (423469901027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082F02AtanPositive.lo) = q11EdgeS002G004082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693879604110 : Int) * 549755813888 = (846939802055 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082F02AtanPositive.hi) = q11EdgeS002G004082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082F02 : EV := ⟨⟨((3420169352473 : Rat) / 1099511627776), ((3420169352597 : Rat) / 1099511627776)⟩, ⟨((1746914145383 : Rat) / 1099511627776), ((13647766761 : Rat) / 8589934592)⟩, ⟨((423469901027 : Rat) / 274877906944), ((846939802055 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G004082F02AtU_exact : edge q11EdgeS002G004082F02U q11EdgeS002G004082Y = q11EdgeS002G004082F02 := by
  refine q11Edge082_exact q11EdgeS002G004082F02U q11EdgeS002G004082Y q11EdgeS002G004082F02LogArgument q11EdgeS002G004082F02AtanArgument q11EdgeS002G004082F02LogValue q11EdgeS002G004082F02AtanValue q11EdgeS002G004082F02
    q11EdgeS002G004082F02LogArgument_exact q11EdgeS002G004082F02AtanArgument_exact q11EdgeS002G004082F02LogValue_exact q11EdgeS002G004082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F02U = N3.frac (983259572907061325261) (200842443147102445000) := rfl
  have hBridge5 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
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
  have hInt17 : 0 < (200842443147102445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200842443147102444999 rfl
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (983259572907061325261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983259572907061325261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082F02LogValue.lo = N3.frac (1746914145383) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G004082F02LogValue.hi = N3.frac (13647766761) (4294967296) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1746914145383 : Int) * (1099511627776 : Int) = (1746914145383 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) = N3.frac (1746914145383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (13647766761 : Int) * (8589934592 : Int) = (13647766761 : Int) * 2 * 4294967296 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) = N3.frac (13647766761) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082F02AtanValue.lo = N3.frac (423469901027) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G004082F02AtanValue.hi = N3.frac (846939802055) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1746914145383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647402517607 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) - (1 : Rat)) = N3.frac (647402517607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (983259572907061325261 : Int) * (647402517607 : Int) * (220828601591179345519779512320000 : Int) = (636564722961215069801913306370427 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) - (1 : Rat))) = N3.frac (636564722961215069801913306370427) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86261172496554431843663872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (423469901027 : Int) * (86261172496554431843663872 : Int) = (19668142877518759265796875 : Int) * 40168488629420489 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.lo) = N3.frac (19668142877518759265796875) (86261172496554431843663872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86261172496554431843663872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((636564722961215069801913306370427 : Int) * 86261172496554431843663872 + (19668142877518759265796875 : Int) * 220828601591179345519779512320000) * (220828601591179345519779512320000 : Int) = (686915168727663093522353306370427 : Int) * 220828601591179345519779512320000 * 86261172496554431843663872 := rfl
  have hBridge57 : ((q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.lo)) = N3.frac (686915168727663093522353306370427) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((13647766761 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (5057832169 : Int) * 8589934592 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) - (1 : Rat)) = N3.frac (5057832169) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (132709496148545279759482880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (983259572907061325261 : Int) * (5057832169 : Int) * (132709496148545279759482880000 : Int) = (382550915255887355243142932393 : Int) * 200842443147102445000 * 8589934592 := rfl
  have hBridge67 : (q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) - (1 : Rat))) = N3.frac (382550915255887355243142932393) (132709496148545279759482880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (846939802055 : Int) * (172522344993108863687327744 : Int) = (39336285755083963728359375 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.hi) = N3.frac (39336285755083963728359375) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (132709496148545279759482880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1725223449931088636873277440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((382550915255887355243142932393 : Int) * 172522344993108863687327744 + (39336285755083963728359375 : Int) * 132709496148545279759482880000) * (1725223449931088636873277440000 : Int) = (5366524755877375255444451871109 : Int) * 132709496148545279759482880000 * 172522344993108863687327744 := rfl
  have hBridge77 : ((q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.hi)) = N3.frac (5366524755877375255444451871109) (1725223449931088636873277440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220828601591179345519779512320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3420169352473 : Int) * 220828601591179345519779512320000 ≤ (686915168727663093522353306370427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156579164486177064297695230820352 rfl
  have hInt80 : (686915168727663093522353306370427 : Int) * 1099511627776 < ((3420169352473 : Int)+1) * 220828601591179345519779512320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64249437105002281222084281499647 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.lo))) = N3.frac (3420169352473) 1099511627776 := root129_rdn_cert (3420169352473 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1725223449931088636873277440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3420169352597 : Int)-1) * 1725223449931088636873277440000 < (5366524755877375255444451871109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684846175743647493653302083583 rfl
  have hInt84 : (5366524755877375255444451871109 : Int) * 1099511627776 ≤ (3420169352597 : Int) * 1725223449931088636873277440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1040377274187441143219975356416 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.hi))) = N3.frac (3420169352597) 1099511627776 := root129_rup_cert (3420169352597 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082F02.g.lo = N3.frac (3420169352473) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3420169352473 : Int) * 1099511627776 = (3420169352473 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.lo))) = q11EdgeS002G004082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082F02.g.hi = N3.frac (3420169352597) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3420169352597 : Int) * 1099511627776 = (3420169352597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F02AtanValue.hi))) = q11EdgeS002G004082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082F02.l.lo = N3.frac (1746914145383) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1746914145383 : Int) * 1099511627776 = (1746914145383 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.lo) = q11EdgeS002G004082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082F02.l.hi = N3.frac (13647766761) (8589934592) := rfl
  have hInt102 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (13647766761 : Int) * 8589934592 = (13647766761 : Int) * 8589934592 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F02LogValue.hi) = q11EdgeS002G004082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082F02.a.lo = N3.frac (423469901027) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423469901027 : Int) * 274877906944 = (423469901027 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G004082F02AtanValue.lo = q11EdgeS002G004082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082F02.a.hi = N3.frac (846939802055) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846939802055 : Int) * 549755813888 = (846939802055 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G004082F02AtanValue.hi = q11EdgeS002G004082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082F02_exact : edge (q11EdgeS002G004082X + frequencyEdge 2) q11EdgeS002G004082Y = q11EdgeS002G004082F02 := by
  rw [q11EdgeS002G004082F02U_exact]
  exact q11EdgeS002G004082F02AtU_exact

end Li2Lean.P0.Q11Data
end
