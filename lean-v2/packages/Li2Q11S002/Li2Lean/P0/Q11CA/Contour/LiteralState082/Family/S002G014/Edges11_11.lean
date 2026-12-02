/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G014.Coordinates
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
def q11EdgeS002G014082F02U : Rat := ((384280303736000669021 : Rat) / 78536866429483645000)
def q11EdgeS002G014082F02LogArgument : Rat := ((147840091584968490892796234025359589098441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082F02AtanArgument : Rat := ((384280303736000669021 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082F02U_exact : q11EdgeS002G014082X + frequencyEdge 2 = q11EdgeS002G014082F02U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 2 + (5 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (384280303736000669021 : Int) * 78536866429483645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G014082X + frequencyEdge 2) = N3.frac (384280303736000669021) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082F02U = N3.frac (384280303736000669021) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384280303736000669021 : Int) * 78536866429483645000 = (384280303736000669021 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X + frequencyEdge 2) = q11EdgeS002G014082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082F02LogArgument_exact : q11EdgeS002G014082F02U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082F02LogArgument := by
  have hBridge1 : q11EdgeS002G014082F02U = N3.frac (384280303736000669021) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384280303736000669021 : Int) * (384280303736000669021 : Int) * (6168039388562555137569341322486025000000 : Int) = (147671351839432929740882171525359589098441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082F02U * q11EdgeS002G014082F02U) = N3.frac (147671351839432929740882171525359589098441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02U ^ 2) = (q11EdgeS002G014082F02U * q11EdgeS002G014082F02U) := pow_two q11EdgeS002G014082F02U
  have hBridge8 : (q11EdgeS002G014082F02U ^ 2) = N3.frac (147671351839432929740882171525359589098441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt10 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2597997271250000 : Int) * (2597997271250000 : Int) * (246721575542502205502773652899441 : Int) = (6749589821422446076562500000000 : Int) * 15707373285896729 * 15707373285896729 := rfl
  have hBridge14 : (q11EdgeS002G014082Y * q11EdgeS002G014082Y) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G014082Y ^ 2) = (q11EdgeS002G014082Y * q11EdgeS002G014082Y) := pow_two q11EdgeS002G014082Y
  have hBridge16 : (q11EdgeS002G014082Y ^ 2) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := hBridge15.trans hBridge14
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((147671351839432929740882171525359589098441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (147840091584968490892796234025359589098441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082F02U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (147840091584968490892796234025359589098441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082F02LogArgument = N3.frac (147840091584968490892796234025359589098441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147840091584968490892796234025359589098441 : Int) * 6168039388562555137569341322486025000000 = (147840091584968490892796234025359589098441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082F02U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082F02AtanArgument_exact : q11EdgeS002G014082F02U / q11EdgeS002G014082Y = q11EdgeS002G014082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G014082F02U = N3.frac (384280303736000669021) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384280303736000669021 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (384280303736000669021 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082F02U / q11EdgeS002G014082Y) = N3.frac (384280303736000669021) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082F02AtanArgument = N3.frac (384280303736000669021) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384280303736000669021 : Int) * 12989986356250000000 = (384280303736000669021 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082F02U / q11EdgeS002G014082Y) = q11EdgeS002G014082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082F02LogK : Int := 5
def q11EdgeS002G014082F02LogDown : Rat := ((411779703983 : Rat) / 549755813888)
def q11EdgeS002G014082F02LogUp : Rat := ((823559407967 : Rat) / 1099511627776)
def q11EdgeS002G014082F02LogY : Rat := ((-137976109905 : Rat) / 961535517871)
theorem q11EdgeS002G014082F02LogK_exact : logRed q11EdgeS002G014082F02LogArgument = q11EdgeS002G014082F02LogK := by
  have hBridge1 : q11EdgeS002G014082F02LogArgument = N3.frac (147840091584968490892796234025359589098441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2091021901176698320519014182567615311161 : Int) * 147840091584968490892796234025359589098441 + (-50119146442121136049170722801773653704387 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082F02LogArgument.num = (147840091584968490892796234025359589098441 : Int) ∧ q11EdgeS002G014082F02LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (2091021901176698320519014182567615311161) (-50119146442121136049170722801773653704387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147840091584968490892796234025359589098441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147840091584968490892796234025359589098441 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147840091584968490892796234025359589098441 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98688630217000882201109461159776400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147840091584968490892796234025359589098441 : Int) * 1 * (98688630217000882201109461159776400000000 : Int) = (147840091584968490892796234025359589098441 : Int) * 6168039388562555137569341322486025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082F02LogArgument / pow2z (4 : Int)) = N3.frac (147840091584968490892796234025359589098441) (98688630217000882201109461159776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98688630217000882201109461159776400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98688630217000882201109461159776399999999 rfl
  have hInt41 : (4 : Int) * 98688630217000882201109461159776400000000 < (147840091584968490892796234025359589098441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48765753886901943873950857436973167295322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G014082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147840091584968490892796234025359589098441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G014082F02LogDown_exact : rdn (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK) = q11EdgeS002G014082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogArgument = N3.frac (147840091584968490892796234025359589098441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197377260434001764402218922319552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147840091584968490892796234025359589098441 : Int) * 1 * (197377260434001764402218922319552800000000 : Int) = (147840091584968490892796234025359589098441 : Int) * 6168039388562555137569341322486025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK) = N3.frac (147840091584968490892796234025359589098441) (197377260434001764402218922319552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197377260434001764402218922319552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823559407966 : Int) * 197377260434001764402218922319552800000000 ≤ (147840091584968490892796234025359589098441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164135927917789223292311239479763413897216 rfl
  have hInt18 : (147840091584968490892796234025359589098441 : Int) * 1099511627776 < ((823559407966 : Int)+1) * 197377260434001764402218922319552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33241332516212541109907682839789386102783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK)) = N3.frac (823559407966) 1099511627776 := root129_rdn_cert (823559407966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F02LogDown = N3.frac (411779703983) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823559407966 : Int) * 549755813888 = (411779703983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK)) = q11EdgeS002G014082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F02LogUp_exact : rup (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK) = q11EdgeS002G014082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogArgument = N3.frac (147840091584968490892796234025359589098441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197377260434001764402218922319552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147840091584968490892796234025359589098441 : Int) * 1 * (197377260434001764402218922319552800000000 : Int) = (147840091584968490892796234025359589098441 : Int) * 6168039388562555137569341322486025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK) = N3.frac (147840091584968490892796234025359589098441) (197377260434001764402218922319552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197377260434001764402218922319552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823559407967 : Int)-1) * 197377260434001764402218922319552800000000 < (147840091584968490892796234025359589098441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164135927917789223292311239479763413897215 rfl
  have hInt18 : (147840091584968490892796234025359589098441 : Int) * 1099511627776 ≤ (823559407967 : Int) * 197377260434001764402218922319552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33241332516212541109907682839789386102784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK)) = N3.frac (823559407967) 1099511627776 := root129_rup_cert (823559407967 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F02LogUp = N3.frac (823559407967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823559407967 : Int) * 1099511627776 = (823559407967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082F02LogArgument / pow2z q11EdgeS002G014082F02LogK)) = q11EdgeS002G014082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F02LogY_exact : logCoordinate q11EdgeS002G014082F02LogDown = q11EdgeS002G014082F02LogY := by
  have hBridge1 : q11EdgeS002G014082F02LogDown = N3.frac (411779703983) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411779703983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137976109905 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082F02LogDown - (1 : Rat)) = N3.frac (-137976109905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411779703983 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961535517871 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082F02LogDown + (1 : Rat)) = N3.frac (961535517871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137976109905 : Int) * 549755813888 * (961535517871 : Int) = (-137976109905 : Int) * 549755813888 * (961535517871 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082F02LogDown - (1 : Rat)) / (q11EdgeS002G014082F02LogDown + (1 : Rat))) = N3.frac (-137976109905) (961535517871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082F02LogDown = ((q11EdgeS002G014082F02LogDown - (1 : Rat)) / (q11EdgeS002G014082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082F02LogDown = N3.frac (-137976109905) (961535517871) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt23 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137976109905 : Int) * 961535517871 = (-137976109905 : Int) * 961535517871 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082F02LogDown = q11EdgeS002G014082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082F02LogH0 : Rat := ((52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452 : Rat) / 52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477)
def q11EdgeS002G014082F02LogH1 : Rat := ((56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077 : Rat) / 168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191)
def q11EdgeS002G014082F02LogH2 : Rat := ((61762694155180401695422830063880150683209355450475036649949106290934839392 : Rat) / 304265503449896989981223281009038827865217374234500963089507236275649727585)
def q11EdgeS002G014082F02LogH3 : Rat := ((9555854636748894255295705826542179144202362534391 : Rat) / 65819116704816600854072927481307439865294561245837)
def q11EdgeS002G014082F02LogH4 : Rat := ((10341392735542623516080276 : Rat) / 91530504660617763876891459)
def q11EdgeS002G014082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F02LogP1 : Rat := ((19037406904516639109025 : Rat) / 924550552127452160372641)
def q11EdgeS002G014082F02LogP2 : Rat := ((362422861648137803098324803386174145836450625 : Rat) / 854793723439176634468479577679317400847981314881)
def q11EdgeS002G014082F02LogP3 : Rat := ((6899591488694937255779625960461533672984639296938549264268404390625 : Rat) / 790300008960771402548631898724776176273291881128573930102616198118570721)
def q11EdgeS002G014082F02LogP4 : Rat := ((131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625 : Rat) / 730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161)
def q11EdgeS002G014082F02LogP5 : Rat := ((2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625 : Rat) / 675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201)
def q11EdgeS002G014082F02LogP6 : Rat := ((47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625 : Rat) / 624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841)
theorem q11EdgeS002G014082F02LogH6_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 6 0 = q11EdgeS002G014082F02LogH6 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082F02LogH5_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 5 1 = q11EdgeS002G014082F02LogH5 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19037406904516639109025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 924550552127452160372641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH6)) = q11EdgeS002G014082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 5 0 q11EdgeS002G014082F02LogH6 q11EdgeS002G014082F02LogH5 q11EdgeS002G014082F02LogH6_exact hBridge32
theorem q11EdgeS002G014082F02LogH4_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 4 2 = q11EdgeS002G014082F02LogH4 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH4 = N3.frac (10341392735542623516080276) (91530504660617763876891459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10170056073401973764099051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19037406904516639109025 : Int) * (1 : Int) * (10170056073401973764099051 : Int) = (19037406904516639109025 : Int) * 924550552127452160372641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH5) = N3.frac (19037406904516639109025) (10170056073401973764099051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10170056073401973764099051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91530504660617763876891459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10170056073401973764099051 + (19037406904516639109025 : Int) * 9) * (91530504660617763876891459 : Int) = (10341392735542623516080276 : Int) * 9 * 10170056073401973764099051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH5)) = N3.frac (10341392735542623516080276) (91530504660617763876891459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91530504660617763876891459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91530504660617763876891459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10341392735542623516080276 : Int) * 91530504660617763876891459 = (10341392735542623516080276 : Int) * 91530504660617763876891459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH5)) = q11EdgeS002G014082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 4 1 q11EdgeS002G014082F02LogH5 q11EdgeS002G014082F02LogH4 q11EdgeS002G014082F02LogH5_exact hBridge32
theorem q11EdgeS002G014082F02LogH3_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 3 3 = q11EdgeS002G014082F02LogH3 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH3 = N3.frac (9555854636748894255295705826542179144202362534391) (65819116704816600854072927481307439865294561245837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F02LogH4 = N3.frac (10341392735542623516080276) (91530504660617763876891459) := rfl
  have hInt19 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91530504660617763876891459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9402730957830942979153275354472491409327794463691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19037406904516639109025 : Int) * (10341392735542623516080276 : Int) * (9402730957830942979153275354472491409327794463691 : Int) = (21874811273993039448918638867098247839224010100 : Int) * 924550552127452160372641 * 91530504660617763876891459 := rfl
  have hBridge23 : ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH4) = N3.frac (21874811273993039448918638867098247839224010100) (9402730957830942979153275354472491409327794463691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9402730957830942979153275354472491409327794463691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65819116704816600854072927481307439865294561245837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9402730957830942979153275354472491409327794463691 + (21874811273993039448918638867098247839224010100 : Int) * 7) * (65819116704816600854072927481307439865294561245837 : Int) = (9555854636748894255295705826542179144202362534391 : Int) * 7 * 9402730957830942979153275354472491409327794463691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH4)) = N3.frac (9555854636748894255295705826542179144202362534391) (65819116704816600854072927481307439865294561245837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65819116704816600854072927481307439865294561245837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65819116704816600854072927481307439865294561245837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9555854636748894255295705826542179144202362534391 : Int) * 65819116704816600854072927481307439865294561245837 = (9555854636748894255295705826542179144202362534391 : Int) * 65819116704816600854072927481307439865294561245837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH4)) = q11EdgeS002G014082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 3 2 q11EdgeS002G014082F02LogH4 q11EdgeS002G014082F02LogH3 q11EdgeS002G014082F02LogH4_exact hBridge32
theorem q11EdgeS002G014082F02LogH2_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 2 4 = q11EdgeS002G014082F02LogH2 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH2 = N3.frac (61762694155180401695422830063880150683209355450475036649949106290934839392) (304265503449896989981223281009038827865217374234500963089507236275649727585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F02LogH3 = N3.frac (9555854636748894255295705826542179144202362534391) (65819116704816600854072927481307439865294561245837) := rfl
  have hInt19 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65819116704816600854072927481307439865294561245837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60853100689979397996244656201807765573043474846900192617901447255129945517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19037406904516639109025 : Int) * (9555854636748894255295705826542179144202362534391 : Int) * (60853100689979397996244656201807765573043474846900192617901447255129945517 : Int) = (181918693040200739835634772414477022033176120714968806409531807160978775 : Int) * 924550552127452160372641 * 65819116704816600854072927481307439865294561245837 := rfl
  have hBridge23 : ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH3) = N3.frac (181918693040200739835634772414477022033176120714968806409531807160978775) (60853100689979397996244656201807765573043474846900192617901447255129945517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60853100689979397996244656201807765573043474846900192617901447255129945517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304265503449896989981223281009038827865217374234500963089507236275649727585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60853100689979397996244656201807765573043474846900192617901447255129945517 + (181918693040200739835634772414477022033176120714968806409531807160978775 : Int) * 5) * (304265503449896989981223281009038827865217374234500963089507236275649727585 : Int) = (61762694155180401695422830063880150683209355450475036649949106290934839392 : Int) * 5 * 60853100689979397996244656201807765573043474846900192617901447255129945517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH3)) = N3.frac (61762694155180401695422830063880150683209355450475036649949106290934839392) (304265503449896989981223281009038827865217374234500963089507236275649727585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304265503449896989981223281009038827865217374234500963089507236275649727585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304265503449896989981223281009038827865217374234500963089507236275649727585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61762694155180401695422830063880150683209355450475036649949106290934839392 : Int) * 304265503449896989981223281009038827865217374234500963089507236275649727585 = (61762694155180401695422830063880150683209355450475036649949106290934839392 : Int) * 304265503449896989981223281009038827865217374234500963089507236275649727585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH3)) = q11EdgeS002G014082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 2 3 q11EdgeS002G014082F02LogH3 q11EdgeS002G014082F02LogH2 q11EdgeS002G014082F02LogH3_exact hBridge32
theorem q11EdgeS002G014082F02LogH1_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 1 5 = q11EdgeS002G014082F02LogH1 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH1 = N3.frac (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077) (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F02LogH2 = N3.frac (61762694155180401695422830063880150683209355450475036649949106290934839392) (304265503449896989981223281009038827865217374234500963089507236275649727585) := rfl
  have hInt19 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304265503449896989981223281009038827865217374234500963089507236275649727585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56261767841587892434367415742767259228540341548455564787834700505320604756592071227422844747400397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19037406904516639109025 : Int) * (61762694155180401695422830063880150683209355450475036649949106290934839392 : Int) * (56261767841587892434367415742767259228540341548455564787834700505320604756592071227422844747400397 : Int) = (235160308030276169976250373615479118397987425042723903845374419559901334228227112045162870542560 : Int) * 924550552127452160372641 * 304265503449896989981223281009038827865217374234500963089507236275649727585 := rfl
  have hBridge23 : ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH2) = N3.frac (235160308030276169976250373615479118397987425042723903845374419559901334228227112045162870542560) (56261767841587892434367415742767259228540341548455564787834700505320604756592071227422844747400397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56261767841587892434367415742767259228540341548455564787834700505320604756592071227422844747400397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56261767841587892434367415742767259228540341548455564787834700505320604756592071227422844747400397 + (235160308030276169976250373615479118397987425042723903845374419559901334228227112045162870542560 : Int) * 3) * (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 : Int) = (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077 : Int) * 3 * 56261767841587892434367415742767259228540341548455564787834700505320604756592071227422844747400397 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH2)) = N3.frac (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077) (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077 : Int) * 168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 = (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077 : Int) * 168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH2)) = q11EdgeS002G014082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 1 4 q11EdgeS002G014082F02LogH2 q11EdgeS002G014082F02LogH1 q11EdgeS002G014082F02LogH2_exact hBridge32
theorem q11EdgeS002G014082F02LogH0_exact : hsum (q11EdgeS002G014082F02LogY ^ 2) 0 6 = q11EdgeS002G014082F02LogH0 := by
  have hBridge1 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt2 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge6 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge8 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F02LogH0 = N3.frac (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452) (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F02LogH1 = N3.frac (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077) (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191) := rfl
  have hInt19 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19037406904516639109025 : Int) * (56967248765678720944296166863613696583734303823583736499370823764000308759276752563558333359028077 : Int) * (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) = (361502898327683022998913010619386064012094919535844600096661288129487353164833446562467586314575595279955269713746364975 : Int) * 924550552127452160372641 * 168785303524763677303102247228301777685621024645366694363504101515961814269776213682268534242201191 := rfl
  have hBridge23 : ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH1) = N3.frac (361502898327683022998913010619386064012094919535844600096661288129487353164833446562467586314575595279955269713746364975) (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 + (361502898327683022998913010619386064012094919535844600096661288129487353164833446562467586314575595279955269713746364975 : Int) * 1) * (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) = (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452 : Int) * 1 * 52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH1)) = N3.frac (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452) (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452 : Int) * 52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 = (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452 : Int) * 52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F02LogY ^ 2) * q11EdgeS002G014082F02LogH1)) = q11EdgeS002G014082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 0 5 q11EdgeS002G014082F02LogH1 q11EdgeS002G014082F02LogH0 q11EdgeS002G014082F02LogH1_exact hBridge32
theorem q11EdgeS002G014082F02LogP0_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F02LogP0 := by
  have hBridge1 : q11EdgeS002G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082F02LogP1_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F02LogP1 := by
  have hBridge1 : q11EdgeS002G014082F02LogP1 = N3.frac (19037406904516639109025) (924550552127452160372641) := rfl
  have hBridge2 : q11EdgeS002G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt4 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge8 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge10 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19037406904516639109025 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 1 * 924550552127452160372641 := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogP0 * (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19037406904516639109025 : Int) * 924550552127452160372641 = (19037406904516639109025 : Int) * 924550552127452160372641 := rfl
  have hBridge19 : (q11EdgeS002G014082F02LogP0 * (q11EdgeS002G014082F02LogY ^ 2)) = q11EdgeS002G014082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 0 q11EdgeS002G014082F02LogP0 q11EdgeS002G014082F02LogP1 q11EdgeS002G014082F02LogP0_exact hBridge19
theorem q11EdgeS002G014082F02LogP2_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F02LogP2 := by
  have hBridge1 : q11EdgeS002G014082F02LogP2 = N3.frac (362422861648137803098324803386174145836450625) (854793723439176634468479577679317400847981314881) := rfl
  have hBridge2 : q11EdgeS002G014082F02LogP1 = N3.frac (19037406904516639109025) (924550552127452160372641) := rfl
  have hBridge3 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt4 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge8 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge10 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge9.trans hBridge8
  have hInt11 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854793723439176634468479577679317400847981314881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19037406904516639109025 : Int) * (19037406904516639109025 : Int) * (854793723439176634468479577679317400847981314881 : Int) = (362422861648137803098324803386174145836450625 : Int) * 924550552127452160372641 * 924550552127452160372641 := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogP1 * (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (362422861648137803098324803386174145836450625) (854793723439176634468479577679317400847981314881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854793723439176634468479577679317400847981314881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854793723439176634468479577679317400847981314881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362422861648137803098324803386174145836450625 : Int) * 854793723439176634468479577679317400847981314881 = (362422861648137803098324803386174145836450625 : Int) * 854793723439176634468479577679317400847981314881 := rfl
  have hBridge19 : (q11EdgeS002G014082F02LogP1 * (q11EdgeS002G014082F02LogY ^ 2)) = q11EdgeS002G014082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 1 q11EdgeS002G014082F02LogP1 q11EdgeS002G014082F02LogP2 q11EdgeS002G014082F02LogP1_exact hBridge19
theorem q11EdgeS002G014082F02LogP3_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F02LogP3 := by
  have hBridge1 : q11EdgeS002G014082F02LogP3 = N3.frac (6899591488694937255779625960461533672984639296938549264268404390625) (790300008960771402548631898724776176273291881128573930102616198118570721) := rfl
  have hBridge2 : q11EdgeS002G014082F02LogP2 = N3.frac (362422861648137803098324803386174145836450625) (854793723439176634468479577679317400847981314881) := rfl
  have hBridge3 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt4 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge8 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge10 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge9.trans hBridge8
  have hInt11 : (854793723439176634468479577679317400847981314881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (790300008960771402548631898724776176273291881128573930102616198118570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362422861648137803098324803386174145836450625 : Int) * (19037406904516639109025 : Int) * (790300008960771402548631898724776176273291881128573930102616198118570721 : Int) = (6899591488694937255779625960461533672984639296938549264268404390625 : Int) * 854793723439176634468479577679317400847981314881 * 924550552127452160372641 := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogP2 * (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (6899591488694937255779625960461533672984639296938549264268404390625) (790300008960771402548631898724776176273291881128573930102616198118570721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (790300008960771402548631898724776176273291881128573930102616198118570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (790300008960771402548631898724776176273291881128573930102616198118570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6899591488694937255779625960461533672984639296938549264268404390625 : Int) * 790300008960771402548631898724776176273291881128573930102616198118570721 = (6899591488694937255779625960461533672984639296938549264268404390625 : Int) * 790300008960771402548631898724776176273291881128573930102616198118570721 := rfl
  have hBridge19 : (q11EdgeS002G014082F02LogP2 * (q11EdgeS002G014082F02LogY ^ 2)) = q11EdgeS002G014082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 2 q11EdgeS002G014082F02LogP2 q11EdgeS002G014082F02LogP3 q11EdgeS002G014082F02LogP2_exact hBridge19
theorem q11EdgeS002G014082F02LogP4_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F02LogP4 := by
  have hBridge1 : q11EdgeS002G014082F02LogP4 = N3.frac (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625) (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161) := rfl
  have hBridge2 : q11EdgeS002G014082F02LogP3 = N3.frac (6899591488694937255779625960461533672984639296938549264268404390625) (790300008960771402548631898724776176273291881128573930102616198118570721) := rfl
  have hBridge3 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt4 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge8 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge10 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge9.trans hBridge8
  have hInt11 : (790300008960771402548631898724776176273291881128573930102616198118570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6899591488694937255779625960461533672984639296938549264268404390625 : Int) * (19037406904516639109025 : Int) * (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 : Int) = (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625 : Int) * 790300008960771402548631898724776176273291881128573930102616198118570721 * 924550552127452160372641 := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogP3 * (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625) (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625 : Int) * 730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 = (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625 : Int) * 730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 := rfl
  have hBridge19 : (q11EdgeS002G014082F02LogP3 * (q11EdgeS002G014082F02LogY ^ 2)) = q11EdgeS002G014082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 3 q11EdgeS002G014082F02LogP3 q11EdgeS002G014082F02LogP4 q11EdgeS002G014082F02LogP3_exact hBridge19
theorem q11EdgeS002G014082F02LogP5_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F02LogP5 := by
  have hBridge1 : q11EdgeS002G014082F02LogP5 = N3.frac (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625) (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201) := rfl
  have hBridge2 : q11EdgeS002G014082F02LogP4 = N3.frac (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625) (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161) := rfl
  have hBridge3 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt4 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge8 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge10 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge9.trans hBridge8
  have hInt11 : (730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131350330645225235262381690906082296660466857072083463586208776757215985587830898062890625 : Int) * (19037406904516639109025 : Int) * (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 : Int) = (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625 : Int) * 730672309631011590056719684971003366604420020109812529712138967601566295540156769187309672044161 * 924550552127452160372641 := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogP4 * (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625) (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625 : Int) * 675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 = (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625 : Int) * 675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 := rfl
  have hBridge19 : (q11EdgeS002G014082F02LogP4 * (q11EdgeS002G014082F02LogY ^ 2)) = q11EdgeS002G014082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 4 q11EdgeS002G014082F02LogP4 q11EdgeS002G014082F02LogP5 q11EdgeS002G014082F02LogP4_exact hBridge19
theorem q11EdgeS002G014082F02LogP6_exact : (q11EdgeS002G014082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F02LogP6 := by
  have hBridge1 : q11EdgeS002G014082F02LogP6 = N3.frac (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625) (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841) := rfl
  have hBridge2 : q11EdgeS002G014082F02LogP5 = N3.frac (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625) (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201) := rfl
  have hBridge3 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hInt4 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge8 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge10 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge9.trans hBridge8
  have hInt11 : (675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2500569691535954386213777772855048018925339191387252285318586786650833269550419632700578406629452410916025390625 : Int) * (19037406904516639109025 : Int) * (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 : Int) = (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625 : Int) * 675543487293592446292277586320180502882374891800663137606951208417355175131697899894470361591291641844520198337968199201 * 924550552127452160372641 := rfl
  have hBridge15 : (q11EdgeS002G014082F02LogP5 * (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625) (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625 : Int) * 624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 = (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625 : Int) * 624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 := rfl
  have hBridge19 : (q11EdgeS002G014082F02LogP5 * (q11EdgeS002G014082F02LogY ^ 2)) = q11EdgeS002G014082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02LogY ^ 2) 5 q11EdgeS002G014082F02LogP5 q11EdgeS002G014082F02LogP6 q11EdgeS002G014082F02LogP5_exact hBridge19
def q11EdgeS002G014082F02LogPositive : QI := ⟨((3492873789117 : Rat) / 1099511627776), ((3492873789169 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082F02LogPositive_exact : logPos q11EdgeS002G014082F02LogArgument q11EdgeS002G014082F02LogK = q11EdgeS002G014082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082F02LogArgument q11EdgeS002G014082F02LogK q11EdgeS002G014082F02LogDown q11EdgeS002G014082F02LogUp q11EdgeS002G014082F02LogY q11EdgeS002G014082F02LogH0 q11EdgeS002G014082F02LogP6 q11EdgeS002G014082F02LogPositive
    q11EdgeS002G014082F02LogDown_exact q11EdgeS002G014082F02LogUp_exact q11EdgeS002G014082F02LogY_exact q11EdgeS002G014082F02LogH0_exact q11EdgeS002G014082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02LogDown = N3.frac (411779703983) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G014082F02LogUp = N3.frac (823559407967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082F02LogY = N3.frac (-137976109905) (961535517871) := rfl
  have hBridge7 : q11EdgeS002G014082F02LogH0 = N3.frac (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452) (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477) := rfl
  have hBridge8 : q11EdgeS002G014082F02LogP6 = N3.frac (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625) (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411779703983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411779703982 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961535517871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961535517870 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137976109905 : Int) * 1 < (0 : Int) * 961535517871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137976109904 rfl
  have hBridge16 : q11EdgeS002G014082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082F02LogY) = N3.frac (137976109905) (961535517871) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137976109905) (961535517871))
  have hInt18 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137976109905 : Int) * (52378351419934301387504287157273284785954961588186906195831904336265835838305571738436685428844032017308010541737297703452 : Int) * (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) = (-7226961172159567976121685518470618761747286180471729918958028285606061042922737375156402021614096218723428924743643977569197249892060 : Int) * 961535517871 * 52016848521606618364505374146653898721942866668651061595735243048136348485140738291874217842529456422028055272023551338477 := rfl
  have hBridge22 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0) = N3.frac (-7226961172159567976121685518470618761747286180471729918958028285606061042922737375156402021614096218723428924743643977569197249892060) (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7226961172159567976121685518470618761747286180471729918958028285606061042922737375156402021614096218723428924743643977569197249892060 : Int) * (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) = (-14453922344319135952243371036941237523494572360943459837916056571212122085845474750312804043228192437446857849487287955138394499784120 : Int) * 1 * 50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) = N3.frac (-14453922344319135952243371036941237523494572360943459837916056571212122085845474750312804043228192437446857849487287955138394499784120) (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (600550184695566253875274505326983806571382035328323087481338391754122140149325715039537808344884585079567156401755299111403005354871117177814983645811318511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137976109905 : Int) * (47604362710871620493825309950718961838487955821628632571948065906139638088819475955825491984514151279915381182622965416906777587890625 : Int) * (600550184695566253875274505326983806571382035328323087481338391754122140149325715039537808344884585079567156401755299111403005354871117177814983645811318511 : Int) = (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * 961535517871 * 624574104163395359163791707857756885154431366011426666504910567155206848336461969858238146182133342615703934505288973280116817180336531878459841 := rfl
  have hBridge32 : ((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) = N3.frac (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625) (600550184695566253875274505326983806571382035328323087481338391754122140149325715039537808344884585079567156401755299111403005354871117177814983645811318511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (961535517871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137976109905 : Int) * (-137976109905 : Int) * (924550552127452160372641 : Int) = (19037406904516639109025 : Int) * 961535517871 * 961535517871 := rfl
  have hBridge37 : (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) = N3.frac (19037406904516639109025) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082F02LogY ^ 2) = (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogY) := pow_two q11EdgeS002G014082F02LogY
  have hBridge39 : (q11EdgeS002G014082F02LogY ^ 2) = N3.frac (19037406904516639109025) (924550552127452160372641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 924550552127452160372641 - (19037406904516639109025 : Int) * 1) * (924550552127452160372641 : Int) = (905513145222935521263616 : Int) * 1 * 924550552127452160372641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2)) = N3.frac (905513145222935521263616) (924550552127452160372641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (600550184695566253875274505326983806571382035328323087481338391754122140149325715039537808344884585079567156401755299111403005354871117177814983645811318511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (924550552127452160372641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (588184264620861617688389217418696038742352194485744686645843138806228226852875515339094848148078412637221037241405859123457552642986994672591596621960052736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (905513145222935521263616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * 924550552127452160372641 * (588184264620861617688389217418696038742352194485744686645843138806228226852875515339094848148078412637221037241405859123457552642986994672591596621960052736 : Int) = (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * 600550184695566253875274505326983806571382035328323087481338391754122140149325715039537808344884585079567156401755299111403005354871117177814983645811318511 * (905513145222935521263616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))) = N3.frac (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625) (588184264620861617688389217418696038742352194485744686645843138806228226852875515339094848148078412637221037241405859123457552642986994672591596621960052736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (588184264620861617688389217418696038742352194485744686645843138806228226852875515339094848148078412637221037241405859123457552642986994672591596621960052736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * (294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 : Int) = (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * 1 * 588184264620861617688389217418696038742352194485744686645843138806228226852875515339094848148078412637221037241405859123457552642986994672591596621960052736 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2)))) = N3.frac (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625) (294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G014082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G014082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((823559407967 : Int) * 549755813888 - (411779703983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G014082F02LogUp - q11EdgeS002G014082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823559407966 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411779703983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (823559407966 : Int) = (1 : Int) * 1099511627776 * (411779703983 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082F02LogUp - q11EdgeS002G014082F02LogDown) / q11EdgeS002G014082F02LogDown) = N3.frac (1) (823559407966) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14453922344319135952243371036941237523494572360943459837916056571212122085845474750312804043228192437446857849487287955138394499784120 : Int) * 294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 - (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * 50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467) * (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) = (-6544108341911999584130697331248220610249081471128043551945330937259365558768474887666960441640205711955395511940600429021006504623822978475711542843979117085 : Int) * 50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 * 294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) = N3.frac (-6544108341911999584130697331248220610249081471128043551945330937259365558768474887666960441640205711955395511940600429021006504623822978475711542843979117085) (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6544108341911999584130697331248220610249081471128043551945330937259365558768474887666960441640205711955395511940600429021006504623822978475711542843979117085 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336) * (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 : Int) = (6860523949373764197648905377256969163842246282809094950987295707773295938706581121356028501967129348383423311119628820278266523608435181421548259108413875402515215955503731 : Int) * 22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogK : Rat) * L2.lo)) = N3.frac (6860523949373764197648905377256969163842246282809094950987295707773295938706581121356028501967129348383423311119628820278266523608435181421548259108413875402515215955503731) (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14453922344319135952243371036941237523494572360943459837916056571212122085845474750312804043228192437446857849487287955138394499784120 : Int) * 294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 + (6568264781352706447601491339631089612394715051463816783841969161417706119219880166185483007056021095025401053153555152540143689606187672119140625 : Int) * 50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467) * (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) = (-6544108340900486807802380538317590943945893670819257434019903152547702307910148145307098896047641328868768263306688666835359011132640850276358641337631460835 : Int) * 50016047381240380522055733974865471209404519333515703072449206569295836422078726141796556004409629209326872858076177214351037403422467 * 294092132310430808844194608709348019371176097242872343322921569403114113426437757669547424074039206318610518620702929561728776321493497336295798310980026368 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) = N3.frac (-6544108340900486807802380538317590943945893670819257434019903152547702307910148145307098896047641328868768263306688666835359011132640850276358641337631460835) (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823559407966 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6544108340900486807802380538317590943945893670819257434019903152547702307910148145307098896047641328868768263306688666835359011132640850276358641337631460835 : Int) * 823559407966 + (1 : Int) * 22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336) * (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) = (-6544108340872990194966845961900717371579644290359222620813880795888679452123105076483829292064747701128048674283770873926637445614261575074902992795341639139 : Int) * 22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 * 823559407966 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogUp - q11EdgeS002G014082F02LogDown) / q11EdgeS002G014082F02LogDown)) = N3.frac (-6544108340872990194966845961900717371579644290359222620813880795888679452123105076483829292064747701128048674283770873926637445614261575074902992795341639139) (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6544108340872990194966845961900717371579644290359222620813880795888679452123105076483829292064747701128048674283770873926637445614261575074902992795341639139 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336) * (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 : Int) = (6860523949472851854554754532710366828873150299792310275254621389346133001430188624808647108843944815028675786469563841633612641455737811968315887676339564567675765343409549 : Int) * 22645094187903172281002984870619797491580559487701170435864960844039786733835707340555151653701018886533009933794125576253115776754999294894776469945462030336 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogUp - q11EdgeS002G014082F02LogDown) / q11EdgeS002G014082F02LogDown)) + ((q11EdgeS002G014082F02LogK : Rat) * L2.hi)) = N3.frac (6860523949472851854554754532710366828873150299792310275254621389346133001430188624808647108843944815028675786469563841633612641455737811968315887676339564567675765343409549) (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492873789117 : Int) * 2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 ≤ (6860523949373764197648905377256969163842246282809094950987295707773295938706581121356028501967129348383423311119628820278266523608435181421548259108413875402515215955503731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1943163225785431249825681198058932124543799905274283348877546233135213940708767748527524189477348248466908746265889050149354030301722143762801492353661099844074457851232256 rfl
  have hInt115 : (6860523949373764197648905377256969163842246282809094950987295707773295938706581121356028501967129348383423311119628820278266523608435181421548259108413875402515215955503731 : Int) * 1099511627776 < ((3492873789117 : Int)+1) * 2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216441246174939031489453314901482522709289950654249293092607655952442722598012812972562752594663592976440132002746277786161924360123949881796178196252500155925542148767743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogK : Rat) * L2.lo))) = N3.frac (3492873789117) 1099511627776 := root129_rdn_cert (3492873789117 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492873789169 : Int)-1) * 2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 < (6860523949472851854554754532710366828873150299792310275254621389346133001430188624808647108843944815028675786469563841633612641455737811968315887676339564567675765343409549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751366092866559390833955025044654172668447308394053324878424631321022216179183648855891390099327449356486500811419079608080665910787549831654572100349665718840854812033023 rfl
  have hInt119 : (6860523949472851854554754532710366828873150299792310275254621389346133001430188624808647108843944815028675786469563841633612641455737811968315887676339564567675765343409549 : Int) * 1099511627776 ≤ (3492873789169 : Int) * 2159604471960370281315134512960414647253089855928532641970153889087656663306780561500086942072011841443348878268635327935515954661846093644597670549913600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408238379093810890481179487915760474584642547534479317091729257766634447127596912644195551972684392086862377457216248327435288751058543812943098449563934281159145187966976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogUp - q11EdgeS002G014082F02LogDown) / q11EdgeS002G014082F02LogDown)) + ((q11EdgeS002G014082F02LogK : Rat) * L2.hi))) = N3.frac (3492873789169) 1099511627776 := root129_rup_cert (3492873789169 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082F02LogPositive.lo = N3.frac (3492873789117) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082F02LogPositive.hi = N3.frac (3492873789169) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492873789117 : Int) * 1099511627776 = (3492873789117 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogK : Rat) * L2.lo))) = q11EdgeS002G014082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492873789169 : Int) * 1099511627776 = (3492873789169 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082F02LogY * q11EdgeS002G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F02LogY) * q11EdgeS002G014082F02LogP6) / ((1 : Rat) - (q11EdgeS002G014082F02LogY ^ 2))))) + ((q11EdgeS002G014082F02LogUp - q11EdgeS002G014082F02LogDown) / q11EdgeS002G014082F02LogDown)) + ((q11EdgeS002G014082F02LogK : Rat) * L2.hi))) = q11EdgeS002G014082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082F02LogValue : QI := ⟨((3492873789117 : Rat) / 1099511627776), ((3492873789169 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082F02LogValue_exact : logI q11EdgeS002G014082F02LogArgument = q11EdgeS002G014082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082F02LogArgument q11EdgeS002G014082F02LogK q11EdgeS002G014082F02LogPositive q11EdgeS002G014082F02LogValue q11EdgeS002G014082F02LogK_exact q11EdgeS002G014082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02LogArgument = N3.frac (147840091584968490892796234025359589098441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (147840091584968490892796234025359589098441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147840091584968490892796234025359589098440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F02LogPositive.lo = N3.frac (3492873789117) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082F02LogPositive.hi = N3.frac (3492873789169) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082F02LogValue.lo = N3.frac (3492873789117) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082F02LogValue.hi = N3.frac (3492873789169) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3492873789117 : Int) * 1099511627776 = (3492873789117 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082F02LogPositive.lo = q11EdgeS002G014082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3492873789169 : Int) * 1099511627776 = (3492873789169 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082F02LogPositive.hi = q11EdgeS002G014082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082F02AtanMagnitude : Rat := ((384280303736000669021 : Rat) / 12989986356250000000)
def q11EdgeS002G014082F02AtanReduced : Rat := ((12989986356250000000 : Rat) / 384280303736000669021)
def q11EdgeS002G014082F02AtanRatio : Rat := ((12989986356250000000 : Rat) / 384280303736000669021)
def q11EdgeS002G014082F02AtanDown : Rat := ((1161476475 : Rat) / 34359738368)
def q11EdgeS002G014082F02AtanUp : Rat := ((37167247201 : Rat) / 1099511627776)
def q11EdgeS002G014082F02AtanIndex : Nat := 0
theorem q11EdgeS002G014082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082F02AtanArgument = q11EdgeS002G014082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082F02AtanArgument = N3.frac (384280303736000669021) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (384280303736000669021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384280303736000669021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082F02AtanMagnitude = N3.frac (384280303736000669021) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384280303736000669021 : Int) * 12989986356250000000 = (384280303736000669021 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082F02AtanArgument = q11EdgeS002G014082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082F02AtanMagnitude = q11EdgeS002G014082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G014082F02AtanMagnitude = N3.frac (384280303736000669021) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (384280303736000669021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371290317379750669020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (384280303736000669021 : Int) = (12989986356250000000 : Int) * 1 * (384280303736000669021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082F02AtanMagnitude) = N3.frac (12989986356250000000) (384280303736000669021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082F02AtanReduced = N3.frac (12989986356250000000) (384280303736000669021) := rfl
  have hInt14 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 384280303736000669021 = (12989986356250000000 : Int) * 384280303736000669021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082F02AtanMagnitude) = q11EdgeS002G014082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082F02AtanIndex_exact : atIdx q11EdgeS002G014082F02AtanReduced = q11EdgeS002G014082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G014082F02AtanReduced = N3.frac (12989986356250000000) (384280303736000669021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384280303736000669021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384280303736000669020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 384280303736000669021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280360412886000669020 rfl
  have hBridge13 : q11EdgeS002G014082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082F02AtanIndex]
theorem q11EdgeS002G014082F02AtanRatio_exact : (q11EdgeS002G014082F02AtanReduced - (q11EdgeS002G014082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082F02AtanReduced * ((q11EdgeS002G014082F02AtanIndex : Rat) / 4)) = q11EdgeS002G014082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G014082F02AtanReduced = N3.frac (12989986356250000000) (384280303736000669021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 384280303736000669021) * (384280303736000669021 : Int) = (12989986356250000000 : Int) * 384280303736000669021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082F02AtanReduced - ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (384280303736000669021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384280303736000669021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082F02AtanReduced * ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082F02AtanReduced * ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (384280303736000669021 : Int) = (12989986356250000000 : Int) * 384280303736000669021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F02AtanReduced - ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F02AtanReduced * ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (384280303736000669021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082F02AtanRatio = N3.frac (12989986356250000000) (384280303736000669021) := rfl
  have hInt35 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384280303736000669021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 384280303736000669021 = (12989986356250000000 : Int) * 384280303736000669021 := rfl
  have hBridge38 : ((q11EdgeS002G014082F02AtanReduced - ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F02AtanReduced * ((q11EdgeS002G014082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082F02AtanDown_exact : rdn q11EdgeS002G014082F02AtanRatio = q11EdgeS002G014082F02AtanDown := by
  have hBridge1 : q11EdgeS002G014082F02AtanRatio = N3.frac (12989986356250000000) (384280303736000669021) := rfl
  have hInt2 : 0 < (384280303736000669021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37167247200 : Int) * 384280303736000669021 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301448126331111008800 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((37167247200 : Int)+1) * 384280303736000669021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82832177404889660220 rfl
  have hBridge5 : (rdn q11EdgeS002G014082F02AtanRatio) = N3.frac (37167247200) 1099511627776 := root129_rdn_cert (37167247200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37167247200 : Int) * 34359738368 = (1161476475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082F02AtanRatio) = q11EdgeS002G014082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082F02AtanUp_exact : rup q11EdgeS002G014082F02AtanRatio = q11EdgeS002G014082F02AtanUp := by
  have hBridge1 : q11EdgeS002G014082F02AtanRatio = N3.frac (12989986356250000000) (384280303736000669021) := rfl
  have hInt2 : 0 < (384280303736000669021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37167247201 : Int)-1) * 384280303736000669021 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301448126331111008799 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (37167247201 : Int) * 384280303736000669021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82832177404889660221 rfl
  have hBridge5 : (rup q11EdgeS002G014082F02AtanRatio) = N3.frac (37167247201) 1099511627776 := root129_rup_cert (37167247201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F02AtanUp = N3.frac (37167247201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37167247201 : Int) * 1099511627776 = (37167247201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082F02AtanRatio) = q11EdgeS002G014082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082F02AtanH0 : Rat := ((176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673 : Rat) / (77 * 2 ^ 350))
def q11EdgeS002G014082F02AtanH1 : Rat := ((149483032137456543885922326906842916785383783087444868458792697971604355036879384354677 : Rat) / (231 * 2 ^ 280))
def q11EdgeS002G014082F02AtanH2 : Rat := ((126600527884322922394022943272258011865842673391451681249473547973 : Rat) / (385 * 2 ^ 210))
def q11EdgeS002G014082F02AtanH3 : Rat := ((15318149051718995052767227905457599768325911 : Rat) / (77 * 2 ^ 140))
def q11EdgeS002G014082F02AtanH4 : Rat := ((12974366579473718507039 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G014082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F02AtanP1 : Rat := ((1349027601978425625 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G014082F02AtanP2 : Rat := ((1819875470899661549258667953656640625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G014082F02AtanP3 : Rat := ((2455062242407128526545534821598877559286860263916015625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G014082F02AtanP4 : Rat := ((3311946729582264870405483890684140776879633647896570232081958160400390625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G014082F02AtanP5 : Rat := ((4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G014082F02AtanP6 : Rat := ((6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G014082F02AtanH6_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 6 0 = q11EdgeS002G014082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082F02AtanH5_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 5 1 = q11EdgeS002G014082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1349027601978425625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH6)) = q11EdgeS002G014082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F02AtanDown ^ 2) 5 0 q11EdgeS002G014082F02AtanH6 q11EdgeS002G014082F02AtanH5 q11EdgeS002G014082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e664a440218d5c9 : q11EdgeS002G014082F02AtanH4 = N3.frac (12974366579473718507039) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanH4_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 4 2 = q11EdgeS002G014082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH4 = N3.frac (12974366579473718507039) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_2e664a440218d5c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1349027601978425625 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-1349027601978425625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH5) = N3.frac (-1349027601978425625) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-1349027601978425625 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12974366579473718507039 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH5)) = N3.frac (12974366579473718507039) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12974366579473718507039 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12974366579473718507039 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH5)) = q11EdgeS002G014082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F02AtanDown ^ 2) 4 1 q11EdgeS002G014082F02AtanH5 q11EdgeS002G014082F02AtanH4 q11EdgeS002G014082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5dbc6fda5c88e256 : q11EdgeS002G014082F02AtanH3 = N3.frac (15318149051718995052767227905457599768325911) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanH3_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 3 3 = q11EdgeS002G014082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH3 = N3.frac (15318149051718995052767227905457599768325911) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_5dbc6fda5c88e256
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F02AtanH4 = N3.frac (12974366579473718507039) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_2e664a440218d5c9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1349027601978425625 : Int) * (12974366579473718507039 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-1944753181544051005511200998306966719375 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH4) = N3.frac (-1944753181544051005511200998306966719375) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-1944753181544051005511200998306966719375 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15318149051718995052767227905457599768325911 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH4)) = N3.frac (15318149051718995052767227905457599768325911) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15318149051718995052767227905457599768325911 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15318149051718995052767227905457599768325911 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH4)) = q11EdgeS002G014082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F02AtanDown ^ 2) 3 2 q11EdgeS002G014082F02AtanH4 q11EdgeS002G014082F02AtanH3 q11EdgeS002G014082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7831df6e5b608ac : q11EdgeS002G014082F02AtanH2 = N3.frac (126600527884322922394022943272258011865842673391451681249473547973) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanH2_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 2 4 = q11EdgeS002G014082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH2 = N3.frac (126600527884322922394022943272258011865842673391451681249473547973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d7831df6e5b608ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F02AtanH3 = N3.frac (15318149051718995052767227905457599768325911) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_5dbc6fda5c88e256
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1349027601978425625 : Int) * (15318149051718995052767227905457599768325911 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-20664605881988570381936756931595403565597652466793645673869375 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH3) = N3.frac (-20664605881988570381936756931595403565597652466793645673869375) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-20664605881988570381936756931595403565597652466793645673869375 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126600527884322922394022943272258011865842673391451681249473547973 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH3)) = N3.frac (126600527884322922394022943272258011865842673391451681249473547973) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126600527884322922394022943272258011865842673391451681249473547973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126600527884322922394022943272258011865842673391451681249473547973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH3)) = q11EdgeS002G014082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F02AtanDown ^ 2) 2 3 q11EdgeS002G014082F02AtanH3 q11EdgeS002G014082F02AtanH2 q11EdgeS002G014082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ed2a69e386151bd : q11EdgeS002G014082F02AtanH1 = N3.frac (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677) (((231 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanH1_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 1 5 = q11EdgeS002G014082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH1 = N3.frac (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0ed2a69e386151bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F02AtanH2 = N3.frac (126600527884322922394022943272258011865842673391451681249473547973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d7831df6e5b608ac
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1349027601978425625 : Int) * (126600527884322922394022943272258011865842673391451681249473547973 : Int) * (((77 * 2 ^ 280 : Nat) : Int) : Int) = (-34157521308198191625413306189346342027181173189958225865619192763758307973890001625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH2) = N3.frac (-34157521308198191625413306189346342027181173189958225865619192763758307973890001625) (((77 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 280 : Nat) : Int) + (-34157521308198191625413306189346342027181173189958225865619192763758307973890001625 : Int) * 3) * (((231 * 2 ^ 280 : Nat) : Int) : Int) = (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677 : Int) * 3 * ((77 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH2)) = N3.frac (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677) (((231 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677 : Int) * ((231 * 2 ^ 280 : Nat) : Int) = (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677 : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH2)) = q11EdgeS002G014082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F02AtanDown ^ 2) 1 4 q11EdgeS002G014082F02AtanH2 q11EdgeS002G014082F02AtanH1 q11EdgeS002G014082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_179f437db035f3b1 : q11EdgeS002G014082F02AtanH0 = N3.frac (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673) (((77 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanH0_exact : hsum (-q11EdgeS002G014082F02AtanDown ^ 2) 0 6 = q11EdgeS002G014082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge8 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (-1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F02AtanH0 = N3.frac (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_179f437db035f3b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F02AtanH1 = N3.frac (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_0ed2a69e386151bd
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1349027601978425625 : Int) * (149483032137456543885922326906842916785383783087444868458792697971604355036879384354677 : Int) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (-67218912126952310928721006400466510640037004798440747649641118591929340484952295244009152042239021799375 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH1) = N3.frac (-67218912126952310928721006400466510640037004798440747649641118591929340484952295244009152042239021799375) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 350 : Nat) : Int) + (-67218912126952310928721006400466510640037004798440747649641118591929340484952295244009152042239021799375 : Int) * 1) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673 : Int) * 1 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH1)) = N3.frac (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673 : Int) * ((77 * 2 ^ 350 : Nat) : Int) = (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673 : Int) * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F02AtanDown ^ 2)) * q11EdgeS002G014082F02AtanH1)) = q11EdgeS002G014082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F02AtanDown ^ 2) 0 5 q11EdgeS002G014082F02AtanH1 q11EdgeS002G014082F02AtanH0 q11EdgeS002G014082F02AtanH1_exact hBridge33
theorem q11EdgeS002G014082F02AtanP0_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4fab4bfeacba1b0 : q11EdgeS002G014082F02AtanP1 = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanP1_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP1 = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b4fab4bfeacba1b0
  have hBridge2 : q11EdgeS002G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge10 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1349027601978425625 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02AtanP0 * (q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1349027601978425625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1349027601978425625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F02AtanP0 * (q11EdgeS002G014082F02AtanDown ^ 2)) = q11EdgeS002G014082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02AtanDown ^ 2) 0 q11EdgeS002G014082F02AtanP0 q11EdgeS002G014082F02AtanP1 q11EdgeS002G014082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0193acae7946bf36 : q11EdgeS002G014082F02AtanP2 = N3.frac (1819875470899661549258667953656640625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanP2_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP2 = N3.frac (1819875470899661549258667953656640625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0193acae7946bf36
  have hBridge2 : q11EdgeS002G014082F02AtanP1 = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b4fab4bfeacba1b0
  have hBridge3 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge10 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1349027601978425625 : Int) * (1349027601978425625 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (1819875470899661549258667953656640625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02AtanP1 * (q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (1819875470899661549258667953656640625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1819875470899661549258667953656640625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (1819875470899661549258667953656640625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F02AtanP1 * (q11EdgeS002G014082F02AtanDown ^ 2)) = q11EdgeS002G014082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02AtanDown ^ 2) 1 q11EdgeS002G014082F02AtanP1 q11EdgeS002G014082F02AtanP2 q11EdgeS002G014082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6b02b47d00fb306 : q11EdgeS002G014082F02AtanP3 = N3.frac (2455062242407128526545534821598877559286860263916015625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanP3_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP3 = N3.frac (2455062242407128526545534821598877559286860263916015625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e6b02b47d00fb306
  have hBridge2 : q11EdgeS002G014082F02AtanP2 = N3.frac (1819875470899661549258667953656640625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0193acae7946bf36
  have hBridge3 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge10 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1819875470899661549258667953656640625 : Int) * (1349027601978425625 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (2455062242407128526545534821598877559286860263916015625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02AtanP2 * (q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (2455062242407128526545534821598877559286860263916015625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2455062242407128526545534821598877559286860263916015625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (2455062242407128526545534821598877559286860263916015625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F02AtanP2 * (q11EdgeS002G014082F02AtanDown ^ 2)) = q11EdgeS002G014082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02AtanDown ^ 2) 2 q11EdgeS002G014082F02AtanP2 q11EdgeS002G014082F02AtanP3 q11EdgeS002G014082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0b7e64690c610ac : q11EdgeS002G014082F02AtanP4 = N3.frac (3311946729582264870405483890684140776879633647896570232081958160400390625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanP4_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP4 = N3.frac (3311946729582264870405483890684140776879633647896570232081958160400390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f0b7e64690c610ac
  have hBridge2 : q11EdgeS002G014082F02AtanP3 = N3.frac (2455062242407128526545534821598877559286860263916015625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e6b02b47d00fb306
  have hBridge3 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge10 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2455062242407128526545534821598877559286860263916015625 : Int) * (1349027601978425625 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (3311946729582264870405483890684140776879633647896570232081958160400390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02AtanP3 * (q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (3311946729582264870405483890684140776879633647896570232081958160400390625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3311946729582264870405483890684140776879633647896570232081958160400390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (3311946729582264870405483890684140776879633647896570232081958160400390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F02AtanP3 * (q11EdgeS002G014082F02AtanDown ^ 2)) = q11EdgeS002G014082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02AtanDown ^ 2) 3 q11EdgeS002G014082F02AtanP3 q11EdgeS002G014082F02AtanP4 q11EdgeS002G014082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea9b671405450434 : q11EdgeS002G014082F02AtanP5 = N3.frac (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanP5_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP5 = N3.frac (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ea9b671405450434
  have hBridge2 : q11EdgeS002G014082F02AtanP4 = N3.frac (3311946729582264870405483890684140776879633647896570232081958160400390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f0b7e64690c610ac
  have hBridge3 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge10 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3311946729582264870405483890684140776879633647896570232081958160400390625 : Int) * (1349027601978425625 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02AtanP4 * (q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F02AtanP4 * (q11EdgeS002G014082F02AtanDown ^ 2)) = q11EdgeS002G014082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02AtanDown ^ 2) 4 q11EdgeS002G014082F02AtanP4 q11EdgeS002G014082F02AtanP5 q11EdgeS002G014082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_928c0fcf32667a8a : q11EdgeS002G014082F02AtanP6 = N3.frac (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanP6_exact : (q11EdgeS002G014082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G014082F02AtanP6 = N3.frac (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_928c0fcf32667a8a
  have hBridge2 : q11EdgeS002G014082F02AtanP5 = N3.frac (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ea9b671405450434
  have hBridge3 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1161476475 : Int) * (1161476475 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1349027601978425625 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F02AtanDown ^ 2) = (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanDown) := pow_two q11EdgeS002G014082F02AtanDown
  have hBridge10 : (q11EdgeS002G014082F02AtanDown ^ 2) = N3.frac (1349027601978425625) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4467907554488652059127919325035802260150270562987229938027768917188497128620243072509765625 : Int) * (1349027601978425625 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F02AtanP5 * (q11EdgeS002G014082F02AtanDown ^ 2)) = N3.frac (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F02AtanP5 * (q11EdgeS002G014082F02AtanDown ^ 2)) = q11EdgeS002G014082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F02AtanDown ^ 2) 5 q11EdgeS002G014082F02AtanP5 q11EdgeS002G014082F02AtanP6 q11EdgeS002G014082F02AtanP5_exact hBridge19
def q11EdgeS002G014082F02AtanSeries : QI := ⟨((3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Rat) / (1001 * 2 ^ 455)), ((3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Rat) / (1001 * 2 ^ 455))⟩
def q11EdgeS002G014082F02AtanShifted : QI := ⟨((3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Rat) / (1001 * 2 ^ 455)), ((3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Rat) / (1001 * 2 ^ 455))⟩
def q11EdgeS002G014082F02AtanPositive : QI := ⟨((13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289 : Rat) / (95462799072265625 * 2 ^ 455)), ((13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS002G014082F02AtanValue : QI := ⟨((844977862961 : Rat) / 549755813888), ((422488931481 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e1f86d4fdc6c39f6 : q11EdgeS002G014082F02AtanSeries.lo = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c99e0000fcf48a42 : q11EdgeS002G014082F02AtanSeries.hi = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanSeries_exact : atser q11EdgeS002G014082F02AtanRatio = q11EdgeS002G014082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082F02AtanRatio q11EdgeS002G014082F02AtanDown q11EdgeS002G014082F02AtanUp q11EdgeS002G014082F02AtanH0 q11EdgeS002G014082F02AtanP6 q11EdgeS002G014082F02AtanSeries
    q11EdgeS002G014082F02AtanDown_exact q11EdgeS002G014082F02AtanUp_exact q11EdgeS002G014082F02AtanH0_exact q11EdgeS002G014082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02AtanDown = N3.frac (1161476475) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G014082F02AtanUp = N3.frac (37167247201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082F02AtanH0 = N3.frac (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_179f437db035f3b1
  have hBridge7 : q11EdgeS002G014082F02AtanP6 = N3.frac (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_928c0fcf32667a8a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1161476475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1161476475 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1161476475 : Int) * (176532174519108554083104487931860227930695467161159205780144699514201132118328377926147419437437438842906673 : Int) * (((77 * 2 ^ 385 : Nat) : Int) : Int) = (205037967784539023538791057699777057729640715496821451243322090581688543373805327286129515058541319500287321310017675 : Int) * 34359738368 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanH0) = N3.frac (205037967784539023538791057699777057729640715496821451243322090581688543373805327286129515058541319500287321310017675) (((77 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1161476475 : Int) * (6027330614093118310491828105534358982668630370851523266442862092870697016373683498025684886038303375244140625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) = N3.frac (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) / (13 : Rat)) = N3.frac (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((205037967784539023538791057699777057729640715496821451243322090581688543373805327286129515058541319500287321310017675 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanH0) - ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) / (13 : Rat))) = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((205037967784539023538791057699777057729640715496821451243322090581688543373805327286129515058541319500287321310017675 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (7000602715316460377028004024321975262574546896214569991888541252538579801370723192052541940896545319259166717529296875 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (3146859387039592802682764900681611988426171469495794259630930675180787909158794975447099962964957815648136246079345170428217865582720108975 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanH0) + ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) / (13 : Rat))) = N3.frac (3146859387039592802682764900681611988426171469495794259630930675180787909158794975447099962964957815648136246079345170428217865582720108975) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37167247201 : Int) * 34359738368 - (1161476475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G014082F02AtanUp - q11EdgeS002G014082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((3146859387039592802682764900681611988426171469495794259630930675180787909158794975447099962964957815648136246079345170428217865582720108975 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 455 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanH0) + ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F02AtanUp - q11EdgeS002G014082F02AtanDown)) = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082F02AtanSeries.lo = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e1f86d4fdc6c39f6
  have hBridge52 : q11EdgeS002G014082F02AtanSeries.hi = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c99e0000fcf48a42
  have hInt53 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanH0) - ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) / (13 : Rat))) = q11EdgeS002G014082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanH0) + ((q11EdgeS002G014082F02AtanDown * q11EdgeS002G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F02AtanUp - q11EdgeS002G014082F02AtanDown)) = q11EdgeS002G014082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_686b90e18e286fa0 : q11EdgeS002G014082F02AtanShifted.lo = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f3074036022d904 : q11EdgeS002G014082F02AtanShifted.hi = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanShifted_exact : atanS q11EdgeS002G014082F02AtanReduced = q11EdgeS002G014082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082F02AtanReduced q11EdgeS002G014082F02AtanRatio q11EdgeS002G014082F02AtanIndex q11EdgeS002G014082F02AtanSeries q11EdgeS002G014082F02AtanShifted
    q11EdgeS002G014082F02AtanIndex_exact q11EdgeS002G014082F02AtanRatio_exact q11EdgeS002G014082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02AtanSeries.lo = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e1f86d4fdc6c39f6
  have hBridge5 : q11EdgeS002G014082F02AtanSeries.hi = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c99e0000fcf48a42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * 1) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * 1 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082F02AtanSeries.lo) = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * 1) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * 1 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082F02AtanSeries.hi) = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082F02AtanShifted.lo = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_686b90e18e286fa0
  have hBridge17 : q11EdgeS002G014082F02AtanShifted.hi = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9f3074036022d904
  have hInt18 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082F02AtanSeries.lo) = q11EdgeS002G014082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082F02AtanSeries.hi) = q11EdgeS002G014082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_93d3bf0434a3b701 : q11EdgeS002G014082F02AtanPositive.lo = N3.frac (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69818a059d6f3f69 : q11EdgeS002G014082F02AtanPositive.hi = N3.frac (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F02AtanPositive_exact : atanP q11EdgeS002G014082F02AtanMagnitude = q11EdgeS002G014082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082F02AtanMagnitude q11EdgeS002G014082F02AtanReduced q11EdgeS002G014082F02AtanShifted q11EdgeS002G014082F02AtanPositive
    q11EdgeS002G014082F02AtanReduced_exact q11EdgeS002G014082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02AtanMagnitude = N3.frac (384280303736000669021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (384280303736000669021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371290317379750669020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082F02AtanShifted.lo = N3.frac (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_686b90e18e286fa0
  have hBridge24 : q11EdgeS002G014082F02AtanShifted.hi = N3.frac (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9f3074036022d904
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) - (3146859387124292581851921873168122993013794357286928094849778099245291389999714040666626063082847658803356086096297337242560058435527821743 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289 : Int) * 100000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F02AtanShifted.hi) = N3.frac (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) - (3146859387039592801604672082522877090363858849750210069194450453163744130407959622556158673553866444072044787181277191262306191083208390225 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223 : Int) * 200000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F02AtanShifted.lo) = N3.frac (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082F02AtanPositive.lo = N3.frac (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_93d3bf0434a3b701
  have hBridge46 : q11EdgeS002G014082F02AtanPositive.hi = N3.frac (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_69818a059d6f3f69
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F02AtanShifted.hi) = q11EdgeS002G014082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F02AtanShifted.lo) = q11EdgeS002G014082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082F02AtanValue_exact : atanI q11EdgeS002G014082F02AtanArgument = q11EdgeS002G014082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082F02AtanArgument q11EdgeS002G014082F02AtanMagnitude q11EdgeS002G014082F02AtanPositive q11EdgeS002G014082F02AtanValue
    q11EdgeS002G014082F02AtanMagnitude_exact q11EdgeS002G014082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02AtanArgument = N3.frac (384280303736000669021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (384280303736000669021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384280303736000669021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F02AtanPositive.lo = N3.frac (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_93d3bf0434a3b701
  have hBridge10 : q11EdgeS002G014082F02AtanPositive.hi = N3.frac (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_69818a059d6f3f69
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689955725922 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8155547370063406494665094419338436954609841256756636933562087503909584800020982102072926673485034197137777962198824344188070667234197934626028367867019264 rfl
  have hInt13 : (13650787047512392314132702465320862684061669213214278917817107568567039805860015869153866999185445719185763842824502131506390469200307632892952576671292289 : Int) * 1099511627776 < ((1689955725922 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 725868194144387663536481895308688764237753983087178720023992688715170173141997893648719344147745699423785564752743577094499355107638865373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS002G014082F02AtanPositive.lo) = N3.frac (1689955725922) 1099511627776 := root129_rdn_cert (1689955725922 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689955725924 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8155547531935730403812520860349982883078151814718073286855771645059679720958727303103277929856364600915260005807992438758821128458313929234896705235714047 rfl
  have hInt17 : (13650787047520469914679815097211920986083788192842087417205196219021777536051293210931053597301934029077560177438710890492014855910871082347197152857220223 : Int) * 1099511627776 ≤ (1689955725924 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 725868032272063754389055454297142835769443425125742366730308547565075252204252692618368087776415295646303521143575482523748893883522870765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS002G014082F02AtanPositive.hi) = N3.frac (1689955725924) 1099511627776 := root129_rup_cert (1689955725924 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082F02AtanValue.lo = N3.frac (844977862961) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G014082F02AtanValue.hi = N3.frac (422488931481) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689955725922 : Int) * 549755813888 = (844977862961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082F02AtanPositive.lo) = q11EdgeS002G014082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689955725924 : Int) * 274877906944 = (422488931481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082F02AtanPositive.hi) = q11EdgeS002G014082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082F02 : EV := ⟨⟨((3444918955087 : Rat) / 1099511627776), ((3444918955215 : Rat) / 1099511627776)⟩, ⟨((3492873789117 : Rat) / 2199023255552), ((3492873789169 : Rat) / 2199023255552)⟩, ⟨((844977862961 : Rat) / 549755813888), ((422488931481 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G014082F02AtU_exact : edge q11EdgeS002G014082F02U q11EdgeS002G014082Y = q11EdgeS002G014082F02 := by
  refine q11Edge082_exact q11EdgeS002G014082F02U q11EdgeS002G014082Y q11EdgeS002G014082F02LogArgument q11EdgeS002G014082F02AtanArgument q11EdgeS002G014082F02LogValue q11EdgeS002G014082F02AtanValue q11EdgeS002G014082F02
    q11EdgeS002G014082F02LogArgument_exact q11EdgeS002G014082F02AtanArgument_exact q11EdgeS002G014082F02LogValue_exact q11EdgeS002G014082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F02U = N3.frac (384280303736000669021) (78536866429483645000) := rfl
  have hBridge5 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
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
  have hInt17 : 0 < (78536866429483645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78536866429483644999 rfl
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (384280303736000669021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384280303736000669021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082F02LogValue.lo = N3.frac (3492873789117) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082F02LogValue.hi = N3.frac (3492873789169) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3492873789117 : Int) * (2199023255552 : Int) = (3492873789117 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) = N3.frac (3492873789117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3492873789169 : Int) * (2199023255552 : Int) = (3492873789169 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) = N3.frac (3492873789169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082F02AtanValue.lo = N3.frac (844977862961) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G014082F02AtanValue.hi = N3.frac (422488931481) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3492873789117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293850533565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) - (1 : Rat)) = N3.frac (1293850533565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34540879139323140653247889408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384280303736000669021 : Int) * (1293850533565 : Int) * (34540879139323140653247889408000 : Int) = (99440255205468945702403563237973 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) - (1 : Rat))) = N3.frac (99440255205468945702403563237973) (34540879139323140653247889408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (844977862961 : Int) * (539701236551924072706998272 : Int) = (137203136389958402823203125 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.lo) = N3.frac (137203136389958402823203125) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34540879139323140653247889408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34540879139323140653247889408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((99440255205468945702403563237973 : Int) * 539701236551924072706998272 + (137203136389958402823203125 : Int) * 34540879139323140653247889408000) * (34540879139323140653247889408000 : Int) = (108221255934426283483088563237973 : Int) * 34540879139323140653247889408000 * 539701236551924072706998272 := rfl
  have hBridge57 : ((q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.lo)) = N3.frac (108221255934426283483088563237973) (34540879139323140653247889408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3492873789169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293850533617 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) - (1 : Rat)) = N3.frac (1293850533617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384280303736000669021 : Int) * (1293850533617 : Int) * (172704395696615703266239447040000 : Int) = (497201276047327304306289850978957 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) - (1 : Rat))) = N3.frac (497201276047327304306289850978957) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (422488931481 : Int) * (269850618275962036353499136 : Int) = (68601568195060388826328125 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.hi) = N3.frac (68601568195060388826328125) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((497201276047327304306289850978957 : Int) * 269850618275962036353499136 + (68601568195060388826328125 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (541106279692165953155139850978957 : Int) * 172704395696615703266239447040000 * 269850618275962036353499136 := rfl
  have hBridge77 : ((q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.hi)) = N3.frac (541106279692165953155139850978957) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34540879139323140653247889408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3444918955087 : Int) * 34540879139323140653247889408000 ≤ (108221255934426283483088563237973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713277542879361557311466242048 rfl
  have hInt80 : (108221255934426283483088563237973 : Int) * 1099511627776 < ((3444918955087 : Int)+1) * 34540879139323140653247889408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33827601596443779095936423165951 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.lo))) = N3.frac (3444918955087) 1099511627776 := root129_rdn_cert (3444918955087 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3444918955215 : Int)-1) * 172704395696615703266239447040000 < (541106279692165953155139850978957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98313137134937435009193326149631 rfl
  have hInt84 : (541106279692165953155139850978957 : Int) * 1099511627776 ≤ (3444918955215 : Int) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74391258561678268257046120890368 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.hi))) = N3.frac (3444918955215) 1099511627776 := root129_rup_cert (3444918955215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082F02.g.lo = N3.frac (3444918955087) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3444918955087 : Int) * 1099511627776 = (3444918955087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.lo))) = q11EdgeS002G014082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082F02.g.hi = N3.frac (3444918955215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3444918955215 : Int) * 1099511627776 = (3444918955215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F02AtanValue.hi))) = q11EdgeS002G014082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082F02.l.lo = N3.frac (3492873789117) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3492873789117 : Int) * 2199023255552 = (3492873789117 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.lo) = q11EdgeS002G014082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082F02.l.hi = N3.frac (3492873789169) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3492873789169 : Int) * 2199023255552 = (3492873789169 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F02LogValue.hi) = q11EdgeS002G014082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082F02.a.lo = N3.frac (844977862961) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844977862961 : Int) * 549755813888 = (844977862961 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G014082F02AtanValue.lo = q11EdgeS002G014082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082F02.a.hi = N3.frac (422488931481) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422488931481 : Int) * 274877906944 = (422488931481 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G014082F02AtanValue.hi = q11EdgeS002G014082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082F02_exact : edge (q11EdgeS002G014082X + frequencyEdge 2) q11EdgeS002G014082Y = q11EdgeS002G014082F02 := by
  rw [q11EdgeS002G014082F02U_exact]
  exact q11EdgeS002G014082F02AtU_exact

end Li2Lean.P0.Q11Data
end
