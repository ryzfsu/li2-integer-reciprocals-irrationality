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
def q11EdgeS002G014082F04U : Rat := ((541354036594967959021 : Rat) / 78536866429483645000)
def q11EdgeS002G014082F04LogArgument : Rat := ((293232932683201469319302852273614335278441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082F04AtanArgument : Rat := ((541354036594967959021 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082F04U_exact : q11EdgeS002G014082X + frequencyEdge 4 = q11EdgeS002G014082F04U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 2 + (9 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (541354036594967959021 : Int) * 78536866429483645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G014082X + frequencyEdge 4) = N3.frac (541354036594967959021) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082F04U = N3.frac (541354036594967959021) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (541354036594967959021 : Int) * 78536866429483645000 = (541354036594967959021 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X + frequencyEdge 4) = q11EdgeS002G014082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082F04LogArgument_exact : q11EdgeS002G014082F04U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082F04LogArgument := by
  have hBridge1 : q11EdgeS002G014082F04U = N3.frac (541354036594967959021) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (541354036594967959021 : Int) * (541354036594967959021 : Int) * (6168039388562555137569341322486025000000 : Int) = (293064192937665908167388789773614335278441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082F04U * q11EdgeS002G014082F04U) = N3.frac (293064192937665908167388789773614335278441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04U ^ 2) = (q11EdgeS002G014082F04U * q11EdgeS002G014082F04U) := pow_two q11EdgeS002G014082F04U
  have hBridge8 : (q11EdgeS002G014082F04U ^ 2) = N3.frac (293064192937665908167388789773614335278441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((293064192937665908167388789773614335278441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (293232932683201469319302852273614335278441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082F04U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (293232932683201469319302852273614335278441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082F04LogArgument = N3.frac (293232932683201469319302852273614335278441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293232932683201469319302852273614335278441 : Int) * 6168039388562555137569341322486025000000 = (293232932683201469319302852273614335278441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082F04U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082F04AtanArgument_exact : q11EdgeS002G014082F04U / q11EdgeS002G014082Y = q11EdgeS002G014082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G014082F04U = N3.frac (541354036594967959021) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (541354036594967959021 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (541354036594967959021 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082F04U / q11EdgeS002G014082Y) = N3.frac (541354036594967959021) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082F04AtanArgument = N3.frac (541354036594967959021) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (541354036594967959021 : Int) * 12989986356250000000 = (541354036594967959021 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082F04U / q11EdgeS002G014082Y) = q11EdgeS002G014082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082F04LogK : Int := 6
def q11EdgeS002G014082F04LogDown : Rat := ((408371534825 : Rat) / 549755813888)
def q11EdgeS002G014082F04LogUp : Rat := ((816743069651 : Rat) / 1099511627776)
def q11EdgeS002G014082F04LogY : Rat := ((-141384279063 : Rat) / 958127348713)
theorem q11EdgeS002G014082F04LogK_exact : logRed q11EdgeS002G014082F04LogArgument = q11EdgeS002G014082F04LogK := by
  have hBridge1 : q11EdgeS002G014082F04LogArgument = N3.frac (293232932683201469319302852273614335278441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2451609676084508690394799372315723531161 : Int) * 293232932683201469319302852273614335278441 + (-116551249080189497648862801981143468456267 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082F04LogArgument.num = (293232932683201469319302852273614335278441 : Int) ∧ q11EdgeS002G014082F04LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (2451609676084508690394799372315723531161) (-116551249080189497648862801981143468456267) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 293232932683201469319302852273614335278441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (293232932683201469319302852273614335278441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 293232932683201469319302852273614335278441 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197377260434001764402218922319552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293232932683201469319302852273614335278441 : Int) * 1 * (197377260434001764402218922319552800000000 : Int) = (293232932683201469319302852273614335278441 : Int) * 6168039388562555137569341322486025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082F04LogArgument / pow2z (5 : Int)) = N3.frac (293232932683201469319302852273614335278441) (197377260434001764402218922319552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197377260434001764402218922319552800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197377260434001764402218922319552799999999 rfl
  have hInt41 : (4 : Int) * 197377260434001764402218922319552800000000 < (293232932683201469319302852273614335278441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90189756313597350349032867542631805835322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G014082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 293232932683201469319302852273614335278441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G014082F04LogDown_exact : rdn (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK) = q11EdgeS002G014082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogArgument = N3.frac (293232932683201469319302852273614335278441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394754520868003528804437844639105600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293232932683201469319302852273614335278441 : Int) * 1 * (394754520868003528804437844639105600000000 : Int) = (293232932683201469319302852273614335278441 : Int) * 6168039388562555137569341322486025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK) = N3.frac (293232932683201469319302852273614335278441) (394754520868003528804437844639105600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394754520868003528804437844639105600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816743069650 : Int) * 394754520868003528804437844639105600000000 ≤ (293232932683201469319302852273614335278441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88894279452842027708456142341846109577216 rfl
  have hInt18 : (293232932683201469319302852273614335278441 : Int) * 1099511627776 < ((816743069650 : Int)+1) * 394754520868003528804437844639105600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305860241415161501095981702297259490422783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK)) = N3.frac (816743069650) 1099511627776 := root129_rdn_cert (816743069650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F04LogDown = N3.frac (408371534825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816743069650 : Int) * 549755813888 = (408371534825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK)) = q11EdgeS002G014082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F04LogUp_exact : rup (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK) = q11EdgeS002G014082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogArgument = N3.frac (293232932683201469319302852273614335278441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394754520868003528804437844639105600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293232932683201469319302852273614335278441 : Int) * 1 * (394754520868003528804437844639105600000000 : Int) = (293232932683201469319302852273614335278441 : Int) * 6168039388562555137569341322486025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK) = N3.frac (293232932683201469319302852273614335278441) (394754520868003528804437844639105600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394754520868003528804437844639105600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816743069651 : Int)-1) * 394754520868003528804437844639105600000000 < (293232932683201469319302852273614335278441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88894279452842027708456142341846109577215 rfl
  have hInt18 : (293232932683201469319302852273614335278441 : Int) * 1099511627776 ≤ (816743069651 : Int) * 394754520868003528804437844639105600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305860241415161501095981702297259490422784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK)) = N3.frac (816743069651) 1099511627776 := root129_rup_cert (816743069651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F04LogUp = N3.frac (816743069651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816743069651 : Int) * 1099511627776 = (816743069651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082F04LogArgument / pow2z q11EdgeS002G014082F04LogK)) = q11EdgeS002G014082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F04LogY_exact : logCoordinate q11EdgeS002G014082F04LogDown = q11EdgeS002G014082F04LogY := by
  have hBridge1 : q11EdgeS002G014082F04LogDown = N3.frac (408371534825) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408371534825 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141384279063 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082F04LogDown - (1 : Rat)) = N3.frac (-141384279063) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408371534825 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958127348713 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082F04LogDown + (1 : Rat)) = N3.frac (958127348713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141384279063 : Int) * 549755813888 * (958127348713 : Int) = (-141384279063 : Int) * 549755813888 * (958127348713 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082F04LogDown - (1 : Rat)) / (q11EdgeS002G014082F04LogDown + (1 : Rat))) = N3.frac (-141384279063) (958127348713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082F04LogDown = ((q11EdgeS002G014082F04LogDown - (1 : Rat)) / (q11EdgeS002G014082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082F04LogDown = N3.frac (-141384279063) (958127348713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt23 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141384279063 : Int) * 958127348713 = (-141384279063 : Int) * 958127348713 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082F04LogDown = q11EdgeS002G014082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082F04LogH0 : Rat := ((252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988 : Rat) / 251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865)
def q11EdgeS002G014082F04LogH1 : Rat := ((277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601 : Rat) / 820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755)
def q11EdgeS002G014082F04LogH2 : Rat := ((60512847019281383539227900753470744157988285040053186517698101768182830688 : Rat) / 297851746073861795192975528204135390625676801946935125582107096148335692465)
def q11EdgeS002G014082F04LogH3 : Rat := ((9429921980539621662382522681572121140844586340631 : Rat) / 64890881292635217703374969614636047270043094940397)
def q11EdgeS002G014082F04LogH4 : Rat := ((10277993809165308071741780 : Rat) / 90882793618828467572880531)
def q11EdgeS002G014082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F04LogP1 : Rat := ((19989514366164260157969 : Rat) / 918008016351802702756369)
def q11EdgeS002G014082F04LogP2 : Rat := ((399580684595087343530992491164804000834204961 : Rat) / 842738718086171658485389215774494120390170064161)
def q11EdgeS002G014082F04LogP3 : Rat := ((7987423835155248532910501780226731045095699594087919440672383484209 : Rat) / 773640898893147519981754618712039975651108576485545780732745704281391409)
def q11EdgeS002G014082F04LogP4 : Rat := ((159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521 : Rat) / 710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921)
def q11EdgeS002G014082F04LogP5 : Rat := ((3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849 : Rat) / 651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849)
def q11EdgeS002G014082F04LogP6 : Rat := ((63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681 : Rat) / 598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281)
theorem q11EdgeS002G014082F04LogH6_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 6 0 = q11EdgeS002G014082F04LogH6 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082F04LogH5_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 5 1 = q11EdgeS002G014082F04LogH5 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19989514366164260157969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918008016351802702756369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH6)) = q11EdgeS002G014082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 5 0 q11EdgeS002G014082F04LogH6 q11EdgeS002G014082F04LogH5 q11EdgeS002G014082F04LogH6_exact hBridge32
theorem q11EdgeS002G014082F04LogH4_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 4 2 = q11EdgeS002G014082F04LogH4 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH4 = N3.frac (10277993809165308071741780) (90882793618828467572880531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10098088179869829730320059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19989514366164260157969 : Int) * (1 : Int) * (10098088179869829730320059 : Int) = (19989514366164260157969 : Int) * 918008016351802702756369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH5) = N3.frac (19989514366164260157969) (10098088179869829730320059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10098088179869829730320059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90882793618828467572880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10098088179869829730320059 + (19989514366164260157969 : Int) * 9) * (90882793618828467572880531 : Int) = (10277993809165308071741780 : Int) * 9 * 10098088179869829730320059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH5)) = N3.frac (10277993809165308071741780) (90882793618828467572880531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90882793618828467572880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90882793618828467572880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10277993809165308071741780 : Int) * 90882793618828467572880531 = (10277993809165308071741780 : Int) * 90882793618828467572880531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH5)) = q11EdgeS002G014082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 4 1 q11EdgeS002G014082F04LogH5 q11EdgeS002G014082F04LogH4 q11EdgeS002G014082F04LogH5_exact hBridge32
theorem q11EdgeS002G014082F04LogH3_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 3 3 = q11EdgeS002G014082F04LogH3 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH3 = N3.frac (9429921980539621662382522681572121140844586340631) (64890881292635217703374969614636047270043094940397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F04LogH4 = N3.frac (10277993809165308071741780) (90882793618828467572880531) := rfl
  have hInt19 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90882793618828467572880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9270125898947888243339281373519435324291870705771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19989514366164260157969 : Int) * (10277993809165308071741780 : Int) * (9270125898947888243339281373519435324291870705771 : Int) = (22828011655961917006177329721812259507530804980 : Int) * 918008016351802702756369 * 90882793618828467572880531 := rfl
  have hBridge23 : ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH4) = N3.frac (22828011655961917006177329721812259507530804980) (9270125898947888243339281373519435324291870705771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9270125898947888243339281373519435324291870705771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64890881292635217703374969614636047270043094940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9270125898947888243339281373519435324291870705771 + (22828011655961917006177329721812259507530804980 : Int) * 7) * (64890881292635217703374969614636047270043094940397 : Int) = (9429921980539621662382522681572121140844586340631 : Int) * 7 * 9270125898947888243339281373519435324291870705771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH4)) = N3.frac (9429921980539621662382522681572121140844586340631) (64890881292635217703374969614636047270043094940397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64890881292635217703374969614636047270043094940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64890881292635217703374969614636047270043094940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9429921980539621662382522681572121140844586340631 : Int) * 64890881292635217703374969614636047270043094940397 = (9429921980539621662382522681572121140844586340631 : Int) * 64890881292635217703374969614636047270043094940397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH4)) = q11EdgeS002G014082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 3 2 q11EdgeS002G014082F04LogH4 q11EdgeS002G014082F04LogH3 q11EdgeS002G014082F04LogH4_exact hBridge32
theorem q11EdgeS002G014082F04LogH2_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 2 4 = q11EdgeS002G014082F04LogH2 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH2 = N3.frac (60512847019281383539227900753470744157988285040053186517698101768182830688) (297851746073861795192975528204135390625676801946935125582107096148335692465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F04LogH3 = N3.frac (9429921980539621662382522681572121140844586340631) (64890881292635217703374969614636047270043094940397) := rfl
  have hInt19 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64890881292635217703374969614636047270043094940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59570349214772359038595105640827078125135360389387025116421419229667138493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19989514366164260157969 : Int) * (9429921980539621662382522681572121140844586340631 : Int) * (59570349214772359038595105640827078125135360389387025116421419229667138493 : Int) = (188499560901804900126559022528733206570584930133232280255336507703138439 : Int) * 918008016351802702756369 * 64890881292635217703374969614636047270043094940397 := rfl
  have hBridge23 : ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH3) = N3.frac (188499560901804900126559022528733206570584930133232280255336507703138439) (59570349214772359038595105640827078125135360389387025116421419229667138493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59570349214772359038595105640827078125135360389387025116421419229667138493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297851746073861795192975528204135390625676801946935125582107096148335692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59570349214772359038595105640827078125135360389387025116421419229667138493 + (188499560901804900126559022528733206570584930133232280255336507703138439 : Int) * 5) * (297851746073861795192975528204135390625676801946935125582107096148335692465 : Int) = (60512847019281383539227900753470744157988285040053186517698101768182830688 : Int) * 5 * 59570349214772359038595105640827078125135360389387025116421419229667138493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH3)) = N3.frac (60512847019281383539227900753470744157988285040053186517698101768182830688) (297851746073861795192975528204135390625676801946935125582107096148335692465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297851746073861795192975528204135390625676801946935125582107096148335692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297851746073861795192975528204135390625676801946935125582107096148335692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60512847019281383539227900753470744157988285040053186517698101768182830688 : Int) * 297851746073861795192975528204135390625676801946935125582107096148335692465 = (60512847019281383539227900753470744157988285040053186517698101768182830688 : Int) * 297851746073861795192975528204135390625676801946935125582107096148335692465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH3)) = q11EdgeS002G014082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 2 3 q11EdgeS002G014082F04LogH3 q11EdgeS002G014082F04LogH2 q11EdgeS002G014082F04LogH3_exact hBridge32
theorem q11EdgeS002G014082F04LogH1_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 1 5 = q11EdgeS002G014082F04LogH1 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH1 = N3.frac (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601) (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F04LogH2 = N3.frac (60512847019281383539227900753470744157988285040053186517698101768182830688) (297851746073861795192975528204135390625676801946935125582107096148335692465) := rfl
  have hInt19 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297851746073861795192975528204135390625676801946935125582107096148335692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273430290580186705352790100232830547354070304900703102692144155244950864021551851058848559804059585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19989514366164260157969 : Int) * (60512847019281383539227900753470744157988285040053186517698101768182830688 : Int) * (273430290580186705352790100232830547354070304900703102692144155244950864021551851058848559804059585 : Int) = (1209622424829425345064293137508540115992874756028257196893534254455579606963014813794884460952672 : Int) * 918008016351802702756369 * 297851746073861795192975528204135390625676801946935125582107096148335692465 := rfl
  have hBridge23 : ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH2) = N3.frac (1209622424829425345064293137508540115992874756028257196893534254455579606963014813794884460952672) (273430290580186705352790100232830547354070304900703102692144155244950864021551851058848559804059585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273430290580186705352790100232830547354070304900703102692144155244950864021551851058848559804059585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273430290580186705352790100232830547354070304900703102692144155244950864021551851058848559804059585 + (1209622424829425345064293137508540115992874756028257196893534254455579606963014813794884460952672 : Int) * 3) * (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 : Int) = (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601 : Int) * 3 * 273430290580186705352790100232830547354070304900703102692144155244950864021551851058848559804059585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH2)) = N3.frac (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601) (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601 : Int) * 820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 = (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601 : Int) * 820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH2)) = q11EdgeS002G014082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 1 4 q11EdgeS002G014082F04LogH2 q11EdgeS002G014082F04LogH1 q11EdgeS002G014082F04LogH2_exact hBridge32
theorem q11EdgeS002G014082F04LogH0_exact : hsum (q11EdgeS002G014082F04LogY ^ 2) 0 6 = q11EdgeS002G014082F04LogH0 := by
  have hBridge1 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt2 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge6 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge8 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F04LogH0 = N3.frac (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988) (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F04LogH1 = N3.frac (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601) (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755) := rfl
  have hInt19 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19989514366164260157969 : Int) * (277059157854674981387982979645356167702048929168787874282824758008317602842440895500233213186917601 : Int) * (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) = (1846092672071132353917278470324091639527213930986136221537786611787228925614548387455546438754214719107393168354815504123 : Int) * 918008016351802702756369 * 820290871740560116058370300698491642062210914702109308076432465734852592064655553176545679412178755 := rfl
  have hBridge23 : ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH1) = N3.frac (1846092672071132353917278470324091639527213930986136221537786611787228925614548387455546438754214719107393168354815504123) (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 + (1846092672071132353917278470324091639527213930986136221537786611787228925614548387455546438754214719107393168354815504123 : Int) * 1) * (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) = (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988 : Int) * 1 * 251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH1)) = N3.frac (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988) (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988 : Int) * 251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 = (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988 : Int) * 251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F04LogY ^ 2) * q11EdgeS002G014082F04LogH1)) = q11EdgeS002G014082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 0 5 q11EdgeS002G014082F04LogH1 q11EdgeS002G014082F04LogH0 q11EdgeS002G014082F04LogH1_exact hBridge32
theorem q11EdgeS002G014082F04LogP0_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F04LogP0 := by
  have hBridge1 : q11EdgeS002G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082F04LogP1_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F04LogP1 := by
  have hBridge1 : q11EdgeS002G014082F04LogP1 = N3.frac (19989514366164260157969) (918008016351802702756369) := rfl
  have hBridge2 : q11EdgeS002G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt4 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge8 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge10 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19989514366164260157969 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 1 * 918008016351802702756369 := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogP0 * (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19989514366164260157969 : Int) * 918008016351802702756369 = (19989514366164260157969 : Int) * 918008016351802702756369 := rfl
  have hBridge19 : (q11EdgeS002G014082F04LogP0 * (q11EdgeS002G014082F04LogY ^ 2)) = q11EdgeS002G014082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 0 q11EdgeS002G014082F04LogP0 q11EdgeS002G014082F04LogP1 q11EdgeS002G014082F04LogP0_exact hBridge19
theorem q11EdgeS002G014082F04LogP2_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F04LogP2 := by
  have hBridge1 : q11EdgeS002G014082F04LogP2 = N3.frac (399580684595087343530992491164804000834204961) (842738718086171658485389215774494120390170064161) := rfl
  have hBridge2 : q11EdgeS002G014082F04LogP1 = N3.frac (19989514366164260157969) (918008016351802702756369) := rfl
  have hBridge3 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt4 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge8 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge10 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge9.trans hBridge8
  have hInt11 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842738718086171658485389215774494120390170064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19989514366164260157969 : Int) * (19989514366164260157969 : Int) * (842738718086171658485389215774494120390170064161 : Int) = (399580684595087343530992491164804000834204961 : Int) * 918008016351802702756369 * 918008016351802702756369 := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogP1 * (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (399580684595087343530992491164804000834204961) (842738718086171658485389215774494120390170064161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842738718086171658485389215774494120390170064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842738718086171658485389215774494120390170064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399580684595087343530992491164804000834204961 : Int) * 842738718086171658485389215774494120390170064161 = (399580684595087343530992491164804000834204961 : Int) * 842738718086171658485389215774494120390170064161 := rfl
  have hBridge19 : (q11EdgeS002G014082F04LogP1 * (q11EdgeS002G014082F04LogY ^ 2)) = q11EdgeS002G014082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 1 q11EdgeS002G014082F04LogP1 q11EdgeS002G014082F04LogP2 q11EdgeS002G014082F04LogP1_exact hBridge19
theorem q11EdgeS002G014082F04LogP3_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F04LogP3 := by
  have hBridge1 : q11EdgeS002G014082F04LogP3 = N3.frac (7987423835155248532910501780226731045095699594087919440672383484209) (773640898893147519981754618712039975651108576485545780732745704281391409) := rfl
  have hBridge2 : q11EdgeS002G014082F04LogP2 = N3.frac (399580684595087343530992491164804000834204961) (842738718086171658485389215774494120390170064161) := rfl
  have hBridge3 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt4 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge8 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge10 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge9.trans hBridge8
  have hInt11 : (842738718086171658485389215774494120390170064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773640898893147519981754618712039975651108576485545780732745704281391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399580684595087343530992491164804000834204961 : Int) * (19989514366164260157969 : Int) * (773640898893147519981754618712039975651108576485545780732745704281391409 : Int) = (7987423835155248532910501780226731045095699594087919440672383484209 : Int) * 842738718086171658485389215774494120390170064161 * 918008016351802702756369 := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogP2 * (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (7987423835155248532910501780226731045095699594087919440672383484209) (773640898893147519981754618712039975651108576485545780732745704281391409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773640898893147519981754618712039975651108576485545780732745704281391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773640898893147519981754618712039975651108576485545780732745704281391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7987423835155248532910501780226731045095699594087919440672383484209 : Int) * 773640898893147519981754618712039975651108576485545780732745704281391409 = (7987423835155248532910501780226731045095699594087919440672383484209 : Int) * 773640898893147519981754618712039975651108576485545780732745704281391409 := rfl
  have hBridge19 : (q11EdgeS002G014082F04LogP2 * (q11EdgeS002G014082F04LogY ^ 2)) = q11EdgeS002G014082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 2 q11EdgeS002G014082F04LogP2 q11EdgeS002G014082F04LogP3 q11EdgeS002G014082F04LogP2_exact hBridge19
theorem q11EdgeS002G014082F04LogP4_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F04LogP4 := by
  have hBridge1 : q11EdgeS002G014082F04LogP4 = N3.frac (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521) (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921) := rfl
  have hBridge2 : q11EdgeS002G014082F04LogP3 = N3.frac (7987423835155248532910501780226731045095699594087919440672383484209) (773640898893147519981754618712039975651108576485545780732745704281391409) := rfl
  have hBridge3 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt4 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge8 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge10 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge9.trans hBridge8
  have hInt11 : (773640898893147519981754618712039975651108576485545780732745704281391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7987423835155248532910501780226731045095699594087919440672383484209 : Int) * (19989514366164260157969 : Int) * (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 : Int) = (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521 : Int) * 773640898893147519981754618712039975651108576485545780732745704281391409 * 918008016351802702756369 := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogP3 * (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521) (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521 : Int) * 710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 = (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521 : Int) * 710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 := rfl
  have hBridge19 : (q11EdgeS002G014082F04LogP3 * (q11EdgeS002G014082F04LogY ^ 2)) = q11EdgeS002G014082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 3 q11EdgeS002G014082F04LogP3 q11EdgeS002G014082F04LogP4 q11EdgeS002G014082F04LogP3_exact hBridge19
theorem q11EdgeS002G014082F04LogP5_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F04LogP5 := by
  have hBridge1 : q11EdgeS002G014082F04LogP5 = N3.frac (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849) (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849) := rfl
  have hBridge2 : q11EdgeS002G014082F04LogP4 = N3.frac (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521) (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921) := rfl
  have hBridge3 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt4 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge8 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge10 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge9.trans hBridge8
  have hInt11 : (710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159664723501478671889842856067766149480917779442944730404418745182856331481185916957011521 : Int) * (19989514366164260157969 : Int) * (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 : Int) = (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849 : Int) * 710208546961523910007247013591767655465117675066761305693880922714158088367667145607398856633921 * 918008016351802702756369 := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogP4 * (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849) (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849 : Int) * 651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 = (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849 : Int) * 651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 := rfl
  have hBridge19 : (q11EdgeS002G014082F04LogP4 * (q11EdgeS002G014082F04LogY ^ 2)) = q11EdgeS002G014082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 4 q11EdgeS002G014082F04LogP4 q11EdgeS002G014082F04LogP5 q11EdgeS002G014082F04LogP4_exact hBridge19
theorem q11EdgeS002G014082F04LogP6_exact : (q11EdgeS002G014082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F04LogP6 := by
  have hBridge1 : q11EdgeS002G014082F04LogP6 = N3.frac (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681) (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281) := rfl
  have hBridge2 : q11EdgeS002G014082F04LogP5 = N3.frac (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849) (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849) := rfl
  have hBridge3 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hInt4 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge8 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge10 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge9.trans hBridge8
  have hInt11 : (651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3191620284202452286689043734298791621881586792922249587565524298951165875396584684528796229927827514221612960849 : Int) * (19989514366164260157969 : Int) * (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 : Int) = (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681 : Int) * 651977139392244679304053106604198876577790236666795388418549377705800077316223803662716449701048635722182698447884192849 * 918008016351802702756369 := rfl
  have hBridge15 : (q11EdgeS002G014082F04LogP5 * (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681) (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681 : Int) * 598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 = (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681 : Int) * 598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 := rfl
  have hBridge19 : (q11EdgeS002G014082F04LogP5 * (q11EdgeS002G014082F04LogY ^ 2)) = q11EdgeS002G014082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04LogY ^ 2) 5 q11EdgeS002G014082F04LogP5 q11EdgeS002G014082F04LogP6 q11EdgeS002G014082F04LogP5_exact hBridge19
def q11EdgeS002G014082F04LogPositive : QI := ⟨((4245858997879 : Rat) / 1099511627776), ((4245858997953 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082F04LogPositive_exact : logPos q11EdgeS002G014082F04LogArgument q11EdgeS002G014082F04LogK = q11EdgeS002G014082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082F04LogArgument q11EdgeS002G014082F04LogK q11EdgeS002G014082F04LogDown q11EdgeS002G014082F04LogUp q11EdgeS002G014082F04LogY q11EdgeS002G014082F04LogH0 q11EdgeS002G014082F04LogP6 q11EdgeS002G014082F04LogPositive
    q11EdgeS002G014082F04LogDown_exact q11EdgeS002G014082F04LogUp_exact q11EdgeS002G014082F04LogY_exact q11EdgeS002G014082F04LogH0_exact q11EdgeS002G014082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04LogDown = N3.frac (408371534825) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G014082F04LogUp = N3.frac (816743069651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082F04LogY = N3.frac (-141384279063) (958127348713) := rfl
  have hBridge7 : q11EdgeS002G014082F04LogH0 = N3.frac (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988) (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865) := rfl
  have hBridge8 : q11EdgeS002G014082F04LogP6 = N3.frac (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681) (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408371534825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408371534824 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958127348713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958127348712 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141384279063 : Int) * 1 < (0 : Int) * 958127348713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141384279062 rfl
  have hBridge16 : q11EdgeS002G014082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082F04LogY) = N3.frac (141384279063) (958127348713) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141384279063) (958127348713))
  have hInt18 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141384279063 : Int) * (252857291338085333885977724512940659121976455047702360762679297028520258692360712797601379573657939472147732070790229750988 : Int) * (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) = (-35750045841658149526242604825139337904060675676579825551034551246652974924909678484433668886675842078035697867059160714047572391964244 : Int) * 958127348713 * 251011198666014201532060446042616567482449241116716224541141510416733029766746164410145833134903724753040338902435414246865 := rfl
  have hBridge22 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0) = N3.frac (-35750045841658149526242604825139337904060675676579825551034551246652974924909678484433668886675842078035697867059160714047572391964244) (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35750045841658149526242604825139337904060675676579825551034551246652974924909678484433668886675842078035697867059160714047572391964244 : Int) * (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) = (-71500091683316299052485209650278675808121351353159651102069102493305949849819356968867337773351684156071395734118321428095144783928488 : Int) * 1 * 240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) = N3.frac (-71500091683316299052485209650278675808121351353159651102069102493305949849819356968867337773351684156071395734118321428095144783928488) (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573458611124033526536571056724260162334246581068255924452349505507815729600467975346902652206417475496939864697764622329473208629607587037897062305595553353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141384279063 : Int) * (63798939522406178889260349789356709661819888323251258415296415748594767118173021986433315349632733337760358181537907795757034552355681 : Int) * (573458611124033526536571056724260162334246581068255924452349505507815729600467975346902652206417475496939864697764622329473208629607587037897062305595553353 : Int) = (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * 958127348713 * 598520240440197303608027666121619186251984638341197706126926606669948699809782021149998602405479477016068846816078497479240348253694997059005281 := rfl
  have hBridge32 : ((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) = N3.frac (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903) (573458611124033526536571056724260162334246581068255924452349505507815729600467975346902652206417475496939864697764622329473208629607587037897062305595553353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958127348713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141384279063 : Int) * (-141384279063 : Int) * (918008016351802702756369 : Int) = (19989514366164260157969 : Int) * 958127348713 * 958127348713 := rfl
  have hBridge37 : (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) = N3.frac (19989514366164260157969) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082F04LogY ^ 2) = (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogY) := pow_two q11EdgeS002G014082F04LogY
  have hBridge39 : (q11EdgeS002G014082F04LogY ^ 2) = N3.frac (19989514366164260157969) (918008016351802702756369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 918008016351802702756369 - (19989514366164260157969 : Int) * 1) * (918008016351802702756369 : Int) = (898018501985638442598400 : Int) * 1 * 918008016351802702756369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2)) = N3.frac (898018501985638442598400) (918008016351802702756369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (573458611124033526536571056724260162334246581068255924452349505507815729600467975346902652206417475496939864697764622329473208629607587037897062305595553353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (918008016351802702756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (560971618699915615234457370916343235278936009564982164747319207778438070632048191511342008148948123500705560011947594364118839571798939448831460770630860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (898018501985638442598400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * 918008016351802702756369 * (560971618699915615234457370916343235278936009564982164747319207778438070632048191511342008148948123500705560011947594364118839571798939448831460770630860800 : Int) = (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * 573458611124033526536571056724260162334246581068255924452349505507815729600467975346902652206417475496939864697764622329473208629607587037897062305595553353 * (898018501985638442598400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))) = N3.frac (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903) (560971618699915615234457370916343235278936009564982164747319207778438070632048191511342008148948123500705560011947594364118839571798939448831460770630860800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (560971618699915615234457370916343235278936009564982164747319207778438070632048191511342008148948123500705560011947594364118839571798939448831460770630860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * (280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 : Int) = (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * 1 * 560971618699915615234457370916343235278936009564982164747319207778438070632048191511342008148948123500705560011947594364118839571798939448831460770630860800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2)))) = N3.frac (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903) (280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G014082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G014082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816743069651 : Int) * 549755813888 - (408371534825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G014082F04LogUp - q11EdgeS002G014082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816743069650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408371534825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (816743069650 : Int) = (1 : Int) * 1099511627776 * (408371534825 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082F04LogUp - q11EdgeS002G014082F04LogDown) / q11EdgeS002G014082F04LogDown) = N3.frac (1) (816743069650) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71500091683316299052485209650278675808121351353159651102069102493305949849819356968867337773351684156071395734118321428095144783928488 : Int) * 280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 - (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * 240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745) * (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) = (-6420840523223303723977386560514036949680042768800555360890207968355741060172299960260621425567500596166822481365541061237832388071827311110592763307230653451 : Int) * 240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 * 280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) = N3.frac (-6420840523223303723977386560514036949680042768800555360890207968355741060172299960260621425567500596166822481365541061237832388071827311110592763307230653451) (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6420840523223303723977386560514036949680042768800555360890207968355741060172299960260621425567500596166822481365541061237832388071827311110592763307230653451 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800) * (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 : Int) = (1590733555300361401231259088901328070871980338276441372774003851849541186524085486002569513387435782024725960787574858034447125157001157389940959549093481273172787103925857 : Int) * 21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogK : Rat) * L2.lo)) = N3.frac (1590733555300361401231259088901328070871980338276441372774003851849541186524085486002569513387435782024725960787574858034447125157001157389940959549093481273172787103925857) (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71500091683316299052485209650278675808121351353159651102069102493305949849819356968867337773351684156071395734118321428095144783928488 : Int) * 280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 + (9020167069359335137314684668279402306078211447138051071254195592062990604337270839247922457432755784785373916557390770308475780495588886537406903 : Int) * 240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745) * (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) = (-6420840521834197995296048949367575510765014813664510798030948103382594938994599407192681716323320537722178090508593478087994209444322040914272074780469990389 : Int) * 240500694275140309293118737834868404811207740550758183604395100366132689561548211319155026619229811058138850598529435831066630122034745 * 280485809349957807617228685458171617639468004782491082373659603889219035316024095755671004074474061750352780005973797182059419785899469724415730385315430400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) = N3.frac (-6420840521834197995296048949367575510765014813664510798030948103382594938994599407192681716323320537722178090508593478087994209444322040914272074780469990389) (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816743069650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6420840521834197995296048949367575510765014813664510798030948103382594938994599407192681716323320537722178090508593478087994209444322040914272074780469990389 : Int) * 816743069650 + (1 : Int) * 21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800) * (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) = (-6420840521807754664311677184779408602429768537898038444752802582062012785831458862484499440566698000565477892538597560828532732258075339930692741180452082677 : Int) * 21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 * 816743069650 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogUp - q11EdgeS002G014082F04LogDown) / q11EdgeS002G014082F04LogDown)) = N3.frac (-6420840521807754664311677184779408602429768537898038444752802582062012785831458862484499440566698000565477892538597560828532732258075339930692741180452082677) (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6420840521807754664311677184779408602429768537898038444752802582062012785831458862484499440566698000565477892538597560828532732258075339930692741180452082677 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800) * (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 : Int) = (1590733555327360856870054823681721840219541867122880585639582304999398500717762851015175965934829690102737751877764801671111756813199885292887650567538765654785184630438303 : Int) * 21597407319946751186526608780279214558239036368251813342771789499469865719333855373186667313734502754777164060459982383018575323514259168780011239669288140800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogUp - q11EdgeS002G014082F04LogDown) / q11EdgeS002G014082F04LogDown)) + ((q11EdgeS002G014082F04LogK : Rat) * L2.hi)) = N3.frac (1590733555327360856870054823681721840219541867122880585639582304999398500717762851015175965934829690102737751877764801671111756813199885292887650567538765654785184630438303) (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245858997879 : Int) * 411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 ≤ (1590733555300361401231259088901328070871980338276441372774003851849541186524085486002569513387435782024725960787574858034447125157001157389940959549093481273172787103925857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398486802569714910516122244136631496231947391159864651819223487423394938973772654923838381795355854980496405974190629528941214278604739911782884178320068744219910085804032 rfl
  have hInt115 : (1590733555300361401231259088901328070871980338276441372774003851849541186524085486002569513387435782024725960787574858034447125157001157389940959549093481273172787103925857 : Int) * 1099511627776 < ((4245858997879 : Int)+1) * 411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13451050670236245843104150140544684764738330585660962781373693886683981759371254019083586926692003348840982263952955352241939322359981172430587037295931255780089914195967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogK : Rat) * L2.lo))) = N3.frac (4245858997879) 1099511627776 := root129_rdn_cert (4245858997879 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245858997953 : Int)-1) * 411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 < (1590733555327360856870054823681721840219541867122880585639582304999398500717762851015175965934829690102737751877764801671111756813199885292887650567538765654785184630438303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13238934531480741049326687488440361737448183004821288607399243017302257831698702956512322606722212234865617564531200917093118517607289407893356656228836621915527869104127 rfl
  have hInt119 : (1590733555327360856870054823681721840219541867122880585639582304999398500717762851015175965934829690102737751877764801671111756813199885292887650567538765654785184630438303 : Int) * 1099511627776 ≤ (4245858997953 : Int) * 411937853239951156359226394277176180996685721745525614600597181310078920733143908942921968722047858329337388238143584881183153600964721084213471215616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398698918708470415309899706788735819259237538740704325993197938292776662901445205986409646115325646094471770673612383964090035083357431676320114559387163378084472130895872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogUp - q11EdgeS002G014082F04LogDown) / q11EdgeS002G014082F04LogDown)) + ((q11EdgeS002G014082F04LogK : Rat) * L2.hi))) = N3.frac (4245858997953) 1099511627776 := root129_rup_cert (4245858997953 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082F04LogPositive.lo = N3.frac (4245858997879) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082F04LogPositive.hi = N3.frac (4245858997953) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245858997879 : Int) * 1099511627776 = (4245858997879 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogK : Rat) * L2.lo))) = q11EdgeS002G014082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245858997953 : Int) * 1099511627776 = (4245858997953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082F04LogY * q11EdgeS002G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F04LogY) * q11EdgeS002G014082F04LogP6) / ((1 : Rat) - (q11EdgeS002G014082F04LogY ^ 2))))) + ((q11EdgeS002G014082F04LogUp - q11EdgeS002G014082F04LogDown) / q11EdgeS002G014082F04LogDown)) + ((q11EdgeS002G014082F04LogK : Rat) * L2.hi))) = q11EdgeS002G014082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082F04LogValue : QI := ⟨((4245858997879 : Rat) / 1099511627776), ((4245858997953 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082F04LogValue_exact : logI q11EdgeS002G014082F04LogArgument = q11EdgeS002G014082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082F04LogArgument q11EdgeS002G014082F04LogK q11EdgeS002G014082F04LogPositive q11EdgeS002G014082F04LogValue q11EdgeS002G014082F04LogK_exact q11EdgeS002G014082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04LogArgument = N3.frac (293232932683201469319302852273614335278441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (293232932683201469319302852273614335278441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293232932683201469319302852273614335278440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F04LogPositive.lo = N3.frac (4245858997879) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082F04LogPositive.hi = N3.frac (4245858997953) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082F04LogValue.lo = N3.frac (4245858997879) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082F04LogValue.hi = N3.frac (4245858997953) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245858997879 : Int) * 1099511627776 = (4245858997879 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082F04LogPositive.lo = q11EdgeS002G014082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4245858997953 : Int) * 1099511627776 = (4245858997953 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082F04LogPositive.hi = q11EdgeS002G014082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082F04AtanMagnitude : Rat := ((541354036594967959021 : Rat) / 12989986356250000000)
def q11EdgeS002G014082F04AtanReduced : Rat := ((12989986356250000000 : Rat) / 541354036594967959021)
def q11EdgeS002G014082F04AtanRatio : Rat := ((12989986356250000000 : Rat) / 541354036594967959021)
def q11EdgeS002G014082F04AtanDown : Rat := ((412237189 : Rat) / 17179869184)
def q11EdgeS002G014082F04AtanUp : Rat := ((26383180097 : Rat) / 1099511627776)
def q11EdgeS002G014082F04AtanIndex : Nat := 0
theorem q11EdgeS002G014082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082F04AtanArgument = q11EdgeS002G014082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082F04AtanArgument = N3.frac (541354036594967959021) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (541354036594967959021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541354036594967959021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082F04AtanMagnitude = N3.frac (541354036594967959021) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541354036594967959021 : Int) * 12989986356250000000 = (541354036594967959021 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082F04AtanArgument = q11EdgeS002G014082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082F04AtanMagnitude = q11EdgeS002G014082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G014082F04AtanMagnitude = N3.frac (541354036594967959021) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (541354036594967959021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528364050238717959020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (541354036594967959021 : Int) = (12989986356250000000 : Int) * 1 * (541354036594967959021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082F04AtanMagnitude) = N3.frac (12989986356250000000) (541354036594967959021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082F04AtanReduced = N3.frac (12989986356250000000) (541354036594967959021) := rfl
  have hInt14 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 541354036594967959021 = (12989986356250000000 : Int) * 541354036594967959021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082F04AtanMagnitude) = q11EdgeS002G014082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082F04AtanIndex_exact : atIdx q11EdgeS002G014082F04AtanReduced = q11EdgeS002G014082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G014082F04AtanReduced = N3.frac (12989986356250000000) (541354036594967959021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (541354036594967959021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541354036594967959020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 541354036594967959021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437434145744967959020 rfl
  have hBridge13 : q11EdgeS002G014082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082F04AtanIndex]
theorem q11EdgeS002G014082F04AtanRatio_exact : (q11EdgeS002G014082F04AtanReduced - (q11EdgeS002G014082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082F04AtanReduced * ((q11EdgeS002G014082F04AtanIndex : Rat) / 4)) = q11EdgeS002G014082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G014082F04AtanReduced = N3.frac (12989986356250000000) (541354036594967959021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 541354036594967959021) * (541354036594967959021 : Int) = (12989986356250000000 : Int) * 541354036594967959021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082F04AtanReduced - ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (541354036594967959021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 541354036594967959021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082F04AtanReduced * ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082F04AtanReduced * ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (541354036594967959021 : Int) = (12989986356250000000 : Int) * 541354036594967959021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F04AtanReduced - ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F04AtanReduced * ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (541354036594967959021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082F04AtanRatio = N3.frac (12989986356250000000) (541354036594967959021) := rfl
  have hInt35 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (541354036594967959021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 541354036594967959021 = (12989986356250000000 : Int) * 541354036594967959021 := rfl
  have hBridge38 : ((q11EdgeS002G014082F04AtanReduced - ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F04AtanReduced * ((q11EdgeS002G014082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082F04AtanDown_exact : rdn q11EdgeS002G014082F04AtanRatio = q11EdgeS002G014082F04AtanDown := by
  have hBridge1 : q11EdgeS002G014082F04AtanRatio = N3.frac (12989986356250000000) (541354036594967959021) := rfl
  have hInt2 : 0 < (541354036594967959021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26383180096 : Int) * 541354036594967959021 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166854260999409153984 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((26383180096 : Int)+1) * 541354036594967959021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374499775595558805036 rfl
  have hBridge5 : (rdn q11EdgeS002G014082F04AtanRatio) = N3.frac (26383180096) 1099511627776 := root129_rdn_cert (26383180096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26383180096 : Int) * 17179869184 = (412237189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082F04AtanRatio) = q11EdgeS002G014082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082F04AtanUp_exact : rup q11EdgeS002G014082F04AtanRatio = q11EdgeS002G014082F04AtanUp := by
  have hBridge1 : q11EdgeS002G014082F04AtanRatio = N3.frac (12989986356250000000) (541354036594967959021) := rfl
  have hInt2 : 0 < (541354036594967959021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26383180097 : Int)-1) * 541354036594967959021 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166854260999409153983 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (26383180097 : Int) * 541354036594967959021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374499775595558805037 rfl
  have hBridge5 : (rup q11EdgeS002G014082F04AtanRatio) = N3.frac (26383180097) 1099511627776 := root129_rup_cert (26383180097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F04AtanUp = N3.frac (26383180097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26383180097 : Int) * 1099511627776 = (26383180097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082F04AtanRatio) = q11EdgeS002G014082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082F04AtanH0 : Rat := ((1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699 : Rat) / (495 * 2 ^ 340))
def q11EdgeS002G014082F04AtanH1 : Rat := ((1251678424981986525669839439500328217854084331330598832021225275503899672706793538701 : Rat) / (495 * 2 ^ 272))
def q11EdgeS002G014082F04AtanH2 : Rat := ((2544343489251167388258873959895786389636347066769854969991447659 : Rat) / (495 * 2 ^ 204))
def q11EdgeS002G014082F04AtanH3 : Rat := ((8620256015516425676987797351615404988857295 : Rat) / (693 * 2 ^ 136))
def q11EdgeS002G014082F04AtanH4 : Rat := ((3245097501472929488927 : Rat) / (99 * 2 ^ 68))
def q11EdgeS002G014082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F04AtanP1 : Rat := ((169939499994621721 : Rat) / (1 * 2 ^ 68))
def q11EdgeS002G014082F04AtanP2 : Rat := ((28879433658422035911787925885001841 : Rat) / (1 * 2 ^ 136))
def q11EdgeS002G014082F04AtanP3 : Rat := ((4907756516040089920254299822052655504378638183588361 : Rat) / (1 * 2 ^ 204))
def q11EdgeS002G014082F04AtanP4 : Rat := ((834021688431199577195724005833501874693704049606480236368108573389281 : Rat) / (1 * 2 ^ 272))
def q11EdgeS002G014082F04AtanP5 : Rat := ((141733228716668239216418676058501750524140518708974668206064695988314083889520471172601 : Rat) / (1 * 2 ^ 340))
def q11EdgeS002G014082F04AtanP6 : Rat := ((24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS002G014082F04AtanH6_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 6 0 = q11EdgeS002G014082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082F04AtanH5_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 5 1 = q11EdgeS002G014082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-169939499994621721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH6)) = q11EdgeS002G014082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F04AtanDown ^ 2) 5 0 q11EdgeS002G014082F04AtanH6 q11EdgeS002G014082F04AtanH5 q11EdgeS002G014082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68d20e67df83bd18 : q11EdgeS002G014082F04AtanH4 = N3.frac (3245097501472929488927) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanH4_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 4 2 = q11EdgeS002G014082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH4 = N3.frac (3245097501472929488927) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_68d20e67df83bd18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-169939499994621721 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-169939499994621721 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH5) = N3.frac (-169939499994621721) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-169939499994621721 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3245097501472929488927 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH5)) = N3.frac (3245097501472929488927) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3245097501472929488927 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3245097501472929488927 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH5)) = q11EdgeS002G014082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F04AtanDown ^ 2) 4 1 q11EdgeS002G014082F04AtanH5 q11EdgeS002G014082F04AtanH4 q11EdgeS002G014082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d33731ad8db19a19 : q11EdgeS002G014082F04AtanH3 = N3.frac (8620256015516425676987797351615404988857295) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanH3_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 3 3 = q11EdgeS002G014082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH3 = N3.frac (8620256015516425676987797351615404988857295) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_d33731ad8db19a19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F04AtanH4 = N3.frac (3245097501472929488927) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_68d20e67df83bd18
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-169939499994621721 : Int) * (3245097501472929488927 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-551470246834105861138385590761223183367 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH4) = N3.frac (-551470246834105861138385590761223183367) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-551470246834105861138385590761223183367 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8620256015516425676987797351615404988857295 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH4)) = N3.frac (8620256015516425676987797351615404988857295) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8620256015516425676987797351615404988857295 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8620256015516425676987797351615404988857295 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH4)) = q11EdgeS002G014082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F04AtanDown ^ 2) 3 2 q11EdgeS002G014082F04AtanH4 q11EdgeS002G014082F04AtanH3 q11EdgeS002G014082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c44d5f152f6a268f : q11EdgeS002G014082F04AtanH2 = N3.frac (2544343489251167388258873959895786389636347066769854969991447659) (((495 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanH2_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 2 4 = q11EdgeS002G014082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH2 = N3.frac (2544343489251167388258873959895786389636347066769854969991447659) (((495 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_c44d5f152f6a268f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F04AtanH3 = N3.frac (8620256015516425676987797351615404988857295) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_d33731ad8db19a19
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-169939499994621721 : Int) * (8620256015516425676987797351615404988857295 : Int) * (((99 * 2 ^ 204 : Nat) : Int) : Int) = (-209274571014641639918798874523034551764495076417776225186385 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH3) = N3.frac (-209274571014641639918798874523034551764495076417776225186385) (((99 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 204 : Nat) : Int) + (-209274571014641639918798874523034551764495076417776225186385 : Int) * 5) * (((495 * 2 ^ 204 : Nat) : Int) : Int) = (2544343489251167388258873959895786389636347066769854969991447659 : Int) * 5 * ((99 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH3)) = N3.frac (2544343489251167388258873959895786389636347066769854969991447659) (((495 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2544343489251167388258873959895786389636347066769854969991447659 : Int) * ((495 * 2 ^ 204 : Nat) : Int) = (2544343489251167388258873959895786389636347066769854969991447659 : Int) * ((495 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH3)) = q11EdgeS002G014082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F04AtanDown ^ 2) 2 3 q11EdgeS002G014082F04AtanH3 q11EdgeS002G014082F04AtanH2 q11EdgeS002G014082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d13e1a82f3c4653b : q11EdgeS002G014082F04AtanH1 = N3.frac (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701) (((495 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanH1_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 1 5 = q11EdgeS002G014082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH1 = N3.frac (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701) (((495 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_d13e1a82f3c4653b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F04AtanH2 = N3.frac (2544343489251167388258873959895786389636347066769854969991447659) (((495 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_c44d5f152f6a268f
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-169939499994621721 : Int) * (2544343489251167388258873959895786389636347066769854969991447659 : Int) * (((495 * 2 ^ 272 : Nat) : Int) : Int) = (-432384460377914571219992632017952442779451652225468785606941710628479866876001139 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((495 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH2) = N3.frac (-432384460377914571219992632017952442779451652225468785606941710628479866876001139) (((495 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 272 : Nat) : Int) + (-432384460377914571219992632017952442779451652225468785606941710628479866876001139 : Int) * 3) * (((495 * 2 ^ 272 : Nat) : Int) : Int) = (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701 : Int) * 3 * ((495 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH2)) = N3.frac (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701) (((495 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701 : Int) * ((495 * 2 ^ 272 : Nat) : Int) = (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701 : Int) * ((495 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH2)) = q11EdgeS002G014082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F04AtanDown ^ 2) 1 4 q11EdgeS002G014082F04AtanH2 q11EdgeS002G014082F04AtanH1 q11EdgeS002G014082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_55aa6c64648fb415 : q11EdgeS002G014082F04AtanH0 = N3.frac (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699) (((495 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanH0_exact : hsum (-q11EdgeS002G014082F04AtanDown ^ 2) 0 6 = q11EdgeS002G014082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge8 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (-169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F04AtanH0 = N3.frac (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699) (((495 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_55aa6c64648fb415
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F04AtanH1 = N3.frac (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701) (((495 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_d13e1a82f3c4653b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-169939499994621721 : Int) * (1251678424981986525669839439500328217854084331330598832021225275503899672706793538701 : Int) * (((495 * 2 ^ 340 : Nat) : Int) : Int) = (-212709605695494423391235985919672968787177778476964253390846610950810674976444302542252768653468724421 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((495 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH1) = N3.frac (-212709605695494423391235985919672968787177778476964253390846610950810674976444302542252768653468724421) (((495 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 340 : Nat) : Int) + (-212709605695494423391235985919672968787177778476964253390846610950810674976444302542252768653468724421 : Int) * 1) * (((495 * 2 ^ 340 : Nat) : Int) : Int) = (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699 : Int) * 1 * ((495 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH1)) = N3.frac (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699) (((495 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699 : Int) * ((495 * 2 ^ 340 : Nat) : Int) = (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699 : Int) * ((495 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F04AtanDown ^ 2)) * q11EdgeS002G014082F04AtanH1)) = q11EdgeS002G014082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F04AtanDown ^ 2) 0 5 q11EdgeS002G014082F04AtanH1 q11EdgeS002G014082F04AtanH0 q11EdgeS002G014082F04AtanH1_exact hBridge33
theorem q11EdgeS002G014082F04AtanP0_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7d93eb4e2d40408a : q11EdgeS002G014082F04AtanP1 = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanP1_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP1 = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_7d93eb4e2d40408a
  have hBridge2 : q11EdgeS002G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge10 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (169939499994621721 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04AtanP0 * (q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169939499994621721 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (169939499994621721 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F04AtanP0 * (q11EdgeS002G014082F04AtanDown ^ 2)) = q11EdgeS002G014082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04AtanDown ^ 2) 0 q11EdgeS002G014082F04AtanP0 q11EdgeS002G014082F04AtanP1 q11EdgeS002G014082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfa7a7b2632aca5b : q11EdgeS002G014082F04AtanP2 = N3.frac (28879433658422035911787925885001841) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanP2_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP2 = N3.frac (28879433658422035911787925885001841) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_cfa7a7b2632aca5b
  have hBridge2 : q11EdgeS002G014082F04AtanP1 = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_7d93eb4e2d40408a
  have hBridge3 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge10 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169939499994621721 : Int) * (169939499994621721 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (28879433658422035911787925885001841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04AtanP1 * (q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (28879433658422035911787925885001841) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28879433658422035911787925885001841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (28879433658422035911787925885001841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F04AtanP1 * (q11EdgeS002G014082F04AtanDown ^ 2)) = q11EdgeS002G014082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04AtanDown ^ 2) 1 q11EdgeS002G014082F04AtanP1 q11EdgeS002G014082F04AtanP2 q11EdgeS002G014082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb64730ea5b63729 : q11EdgeS002G014082F04AtanP3 = N3.frac (4907756516040089920254299822052655504378638183588361) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanP3_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP3 = N3.frac (4907756516040089920254299822052655504378638183588361) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_cb64730ea5b63729
  have hBridge2 : q11EdgeS002G014082F04AtanP2 = N3.frac (28879433658422035911787925885001841) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_cfa7a7b2632aca5b
  have hBridge3 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge10 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28879433658422035911787925885001841 : Int) * (169939499994621721 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (4907756516040089920254299822052655504378638183588361 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04AtanP2 * (q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (4907756516040089920254299822052655504378638183588361) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4907756516040089920254299822052655504378638183588361 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (4907756516040089920254299822052655504378638183588361 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F04AtanP2 * (q11EdgeS002G014082F04AtanDown ^ 2)) = q11EdgeS002G014082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04AtanDown ^ 2) 2 q11EdgeS002G014082F04AtanP2 q11EdgeS002G014082F04AtanP3 q11EdgeS002G014082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49038d79ec491dff : q11EdgeS002G014082F04AtanP4 = N3.frac (834021688431199577195724005833501874693704049606480236368108573389281) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanP4_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP4 = N3.frac (834021688431199577195724005833501874693704049606480236368108573389281) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_49038d79ec491dff
  have hBridge2 : q11EdgeS002G014082F04AtanP3 = N3.frac (4907756516040089920254299822052655504378638183588361) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_cb64730ea5b63729
  have hBridge3 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge10 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4907756516040089920254299822052655504378638183588361 : Int) * (169939499994621721 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (834021688431199577195724005833501874693704049606480236368108573389281 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04AtanP3 * (q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (834021688431199577195724005833501874693704049606480236368108573389281) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834021688431199577195724005833501874693704049606480236368108573389281 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (834021688431199577195724005833501874693704049606480236368108573389281 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F04AtanP3 * (q11EdgeS002G014082F04AtanDown ^ 2)) = q11EdgeS002G014082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04AtanDown ^ 2) 3 q11EdgeS002G014082F04AtanP3 q11EdgeS002G014082F04AtanP4 q11EdgeS002G014082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a163891ffba0eb00 : q11EdgeS002G014082F04AtanP5 = N3.frac (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanP5_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP5 = N3.frac (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a163891ffba0eb00
  have hBridge2 : q11EdgeS002G014082F04AtanP4 = N3.frac (834021688431199577195724005833501874693704049606480236368108573389281) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_49038d79ec491dff
  have hBridge3 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge10 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834021688431199577195724005833501874693704049606480236368108573389281 : Int) * (169939499994621721 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04AtanP4 * (q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F04AtanP4 * (q11EdgeS002G014082F04AtanDown ^ 2)) = q11EdgeS002G014082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04AtanDown ^ 2) 4 q11EdgeS002G014082F04AtanP4 q11EdgeS002G014082F04AtanP5 q11EdgeS002G014082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77fb990f0fda3b63 : q11EdgeS002G014082F04AtanP6 = N3.frac (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanP6_exact : (q11EdgeS002G014082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G014082F04AtanP6 = N3.frac (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_77fb990f0fda3b63
  have hBridge2 : q11EdgeS002G014082F04AtanP5 = N3.frac (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a163891ffba0eb00
  have hBridge3 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (412237189 : Int) * (412237189 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (169939499994621721 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F04AtanDown ^ 2) = (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanDown) := pow_two q11EdgeS002G014082F04AtanDown
  have hBridge10 : (q11EdgeS002G014082F04AtanDown ^ 2) = N3.frac (169939499994621721) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141733228716668239216418676058501750524140518708974668206064695988314083889520471172601 : Int) * (169939499994621721 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F04AtanP5 * (q11EdgeS002G014082F04AtanDown ^ 2)) = N3.frac (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F04AtanP5 * (q11EdgeS002G014082F04AtanDown ^ 2)) = q11EdgeS002G014082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F04AtanDown ^ 2) 5 q11EdgeS002G014082F04AtanP5 q11EdgeS002G014082F04AtanP6 q11EdgeS002G014082F04AtanP5_exact hBridge19
def q11EdgeS002G014082F04AtanSeries : QI := ⟨((134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Rat) / (495 * 2 ^ 442)), ((134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Rat) / (495 * 2 ^ 442))⟩
def q11EdgeS002G014082F04AtanShifted : QI := ⟨((134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Rat) / (495 * 2 ^ 442)), ((134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Rat) / (495 * 2 ^ 442))⟩
def q11EdgeS002G014082F04AtanPositive : QI := ⟨((165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733 : Rat) / (9441375732421875 * 2 ^ 442)), ((165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531 : Rat) / (9441375732421875 * 2 ^ 442))⟩
def q11EdgeS002G014082F04AtanValue : QI := ⟨((850365353973 : Rat) / 549755813888), ((425182676987 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1ea15e58a52edc74 : q11EdgeS002G014082F04AtanSeries.lo = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5be6f30872ea04e5 : q11EdgeS002G014082F04AtanSeries.hi = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanSeries_exact : atser q11EdgeS002G014082F04AtanRatio = q11EdgeS002G014082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082F04AtanRatio q11EdgeS002G014082F04AtanDown q11EdgeS002G014082F04AtanUp q11EdgeS002G014082F04AtanH0 q11EdgeS002G014082F04AtanP6 q11EdgeS002G014082F04AtanSeries
    q11EdgeS002G014082F04AtanDown_exact q11EdgeS002G014082F04AtanUp_exact q11EdgeS002G014082F04AtanH0_exact q11EdgeS002G014082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04AtanDown = N3.frac (412237189) (17179869184) := rfl
  have hBridge5 : q11EdgeS002G014082F04AtanUp = N3.frac (26383180097) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082F04AtanH0 = N3.frac (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699) (((495 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_55aa6c64648fb415
  have hBridge7 : q11EdgeS002G014082F04AtanP6 = N3.frac (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_77fb990f0fda3b63
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (412237189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 412237189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (412237189 : Int) * (1108460937772317589802542692895460244701427343352674555522103758366126165559203223660992106400792053584699 : Int) * (((495 * 2 ^ 374 : Nat) : Int) : Int) = (456948821103564125235455264771714802136968552311444394400256480715187083309474550001745674893851423543293689171111 : Int) * 17179869184 * ((495 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanH0) = N3.frac (456948821103564125235455264771714802136968552311444394400256480715187083309474550001745674893851423543293689171111) (((495 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (412237189 : Int) * (24086074020733961390709527859099117212543934942836576682782945834361455832067830228048981369322294666321 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (9929175448353295960540626480152208152080627279833826058093386287896426162159298390540141034002793588273862011669 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) = N3.frac (9929175448353295960540626480152208152080627279833826058093386287896426162159298390540141034002793588273862011669) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9929175448353295960540626480152208152080627279833826058093386287896426162159298390540141034002793588273862011669 : Int) * 1 * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (763782726796407381580048190780939088621586713833371235237952791376648166319946030041549310307907199097989385513 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) / (13 : Rat)) = N3.frac (763782726796407381580048190780939088621586713833371235237952791376648166319946030041549310307907199097989385513) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((456948821103564125235455264771714802136968552311444394400256480715187083309474550001745674893851423543293689171111 : Int) * ((1 * 2 ^ 442 : Nat) : Int) - (763782726796407381580048190780939088621586713833371235237952791376648166319946030041549310307907199097989385513 : Int) * ((495 * 2 ^ 374 : Nat) : Int)) * (((495 * 2 ^ 442 : Nat) : Int) : Int) = (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * ((495 * 2 ^ 374 : Nat) : Int) * ((1 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanH0) - ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) / (13 : Rat))) = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((456948821103564125235455264771714802136968552311444394400256480715187083309474550001745674893851423543293689171111 : Int) * ((1 * 2 ^ 442 : Nat) : Int) + (763782726796407381580048190780939088621586713833371235237952791376648166319946030041549310307907199097989385513 : Int) * ((495 * 2 ^ 374 : Nat) : Int)) * (((495 * 2 ^ 442 : Nat) : Int) : Int) = (134867487322891801933272359862639731861577651622211502802560029913804470230741038002829176251386774850179501719075063746578568914874951 : Int) * ((495 * 2 ^ 374 : Nat) : Int) * ((1 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanH0) + ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) / (13 : Rat))) = N3.frac (134867487322891801933272359862639731861577651622211502802560029913804470230741038002829176251386774850179501719075063746578568914874951) (((495 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26383180097 : Int) * 17179869184 - (412237189 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS002G014082F04AtanUp - q11EdgeS002G014082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((134867487322891801933272359862639731861577651622211502802560029913804470230741038002829176251386774850179501719075063746578568914874951 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 442 : Nat) : Int)) * (((495 * 2 ^ 442 : Nat) : Int) : Int) = (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * ((495 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanH0) + ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F04AtanUp - q11EdgeS002G014082F04AtanDown)) = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082F04AtanSeries.lo = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1ea15e58a52edc74
  have hBridge52 : q11EdgeS002G014082F04AtanSeries.hi = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5be6f30872ea04e5
  have hInt53 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * ((495 * 2 ^ 442 : Nat) : Int) = (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanH0) - ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) / (13 : Rat))) = q11EdgeS002G014082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * ((495 * 2 ^ 442 : Nat) : Int) = (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanH0) + ((q11EdgeS002G014082F04AtanDown * q11EdgeS002G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F04AtanUp - q11EdgeS002G014082F04AtanDown)) = q11EdgeS002G014082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_52bad99ce3949a18 : q11EdgeS002G014082F04AtanShifted.lo = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55cbeea23d4539a0 : q11EdgeS002G014082F04AtanShifted.hi = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanShifted_exact : atanS q11EdgeS002G014082F04AtanReduced = q11EdgeS002G014082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082F04AtanReduced q11EdgeS002G014082F04AtanRatio q11EdgeS002G014082F04AtanIndex q11EdgeS002G014082F04AtanSeries q11EdgeS002G014082F04AtanShifted
    q11EdgeS002G014082F04AtanIndex_exact q11EdgeS002G014082F04AtanRatio_exact q11EdgeS002G014082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04AtanSeries.lo = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1ea15e58a52edc74
  have hBridge5 : q11EdgeS002G014082F04AtanSeries.hi = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5be6f30872ea04e5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 442 : Nat) : Int) + (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * 1) * (((495 * 2 ^ 442 : Nat) : Int) : Int) = (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * 1 * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082F04AtanSeries.lo) = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 442 : Nat) : Int) + (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * 1) * (((495 * 2 ^ 442 : Nat) : Int) : Int) = (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * 1 * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082F04AtanSeries.hi) = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082F04AtanShifted.lo = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_52bad99ce3949a18
  have hBridge17 : q11EdgeS002G014082F04AtanShifted.hi = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_55cbeea23d4539a0
  have hInt18 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * ((495 * 2 ^ 442 : Nat) : Int) = (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082F04AtanSeries.lo) = q11EdgeS002G014082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * ((495 * 2 ^ 442 : Nat) : Int) = (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082F04AtanSeries.hi) = q11EdgeS002G014082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb7f62d4c2f912ce : q11EdgeS002G014082F04AtanPositive.lo = N3.frac (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_770094f817feb5c7 : q11EdgeS002G014082F04AtanPositive.hi = N3.frac (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS002G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F04AtanPositive_exact : atanP q11EdgeS002G014082F04AtanMagnitude = q11EdgeS002G014082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082F04AtanMagnitude q11EdgeS002G014082F04AtanReduced q11EdgeS002G014082F04AtanShifted q11EdgeS002G014082F04AtanPositive
    q11EdgeS002G014082F04AtanReduced_exact q11EdgeS002G014082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04AtanMagnitude = N3.frac (541354036594967959021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (541354036594967959021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528364050238717959020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082F04AtanShifted.lo = N3.frac (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_52bad99ce3949a18
  have hBridge24 : q11EdgeS002G014082F04AtanShifted.hi = N3.frac (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431) (((495 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_55cbeea23d4539a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 442 : Nat) : Int) - (134867487328004656691884438870158451822143615133384320272361892469209175756691520294422521816753472649674174625318152027084608951759431 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) = (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733 : Int) * 100000000000000000000 * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F04AtanShifted.hi) = N3.frac (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 442 : Nat) : Int) - (134867487322891801932516214963111288553813403913338373104824659067109432707855464739366294566730028280438367901870235619471559423217081 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) = (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531 : Int) * 200000000000000000000 * ((495 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F04AtanShifted.lo) = N3.frac (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082F04AtanPositive.lo = N3.frac (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cb7f62d4c2f912ce
  have hBridge46 : q11EdgeS002G014082F04AtanPositive.hi = N3.frac (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_770094f817feb5c7
  have hInt47 : (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733 : Int) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) = (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733 : Int) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F04AtanShifted.hi) = q11EdgeS002G014082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531 : Int) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) = (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531 : Int) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F04AtanShifted.lo) = q11EdgeS002G014082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082F04AtanValue_exact : atanI q11EdgeS002G014082F04AtanArgument = q11EdgeS002G014082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082F04AtanArgument q11EdgeS002G014082F04AtanMagnitude q11EdgeS002G014082F04AtanPositive q11EdgeS002G014082F04AtanValue
    q11EdgeS002G014082F04AtanMagnitude_exact q11EdgeS002G014082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04AtanArgument = N3.frac (541354036594967959021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (541354036594967959021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541354036594967959021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F04AtanPositive.lo = N3.frac (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cb7f62d4c2f912ce
  have hBridge10 : q11EdgeS002G014082F04AtanPositive.hi = N3.frac (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531) (((9441375732421875 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_770094f817feb5c7
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1700730707946 : Int) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) ≤ (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39700774213316148078896789017238159720499630193689180866997316004980291341384309903388950594276627700007076865774129842910196437950972231866864631808 rfl
  have hInt13 : (165855199684930594468681942236668112562397630174703562586256353383669434193111270185604066848882667653320753676513463824672209639040675076757498547733 : Int) * 1099511627776 < ((1700730707946 : Int)+1) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67523561614012239068862197010170155373331334830609975750923574026600767046411368487610059641781895046727973870623898911413413571649027768133135368191 rfl
  have hBridge14 : (rdn q11EdgeS002G014082F04AtanPositive.lo) = N3.frac (1700730707946) 1099511627776 := root129_rdn_cert (1700730707946 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1700730707948 : Int)-1) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) < (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39700774818645676075787081505508238619721428509418437934179674749696352204653310185072227417461762027462435808264212660257770733871002429486379565055 rfl
  have hInt17 : (165855199685028114434568562571258382337574486079344044010959845698912766505910424645585890049490611277538089401587645224867010257570656210214175191531 : Int) * 1099511627776 ≤ (1700730707948 : Int) * ((9441375732421875 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67523561008682711071971904521900076474109536514880718683741215281884706183142368205926782818596760719272614928133816094065839275728997570513620434944 rfl
  have hBridge18 : (rup q11EdgeS002G014082F04AtanPositive.hi) = N3.frac (1700730707948) 1099511627776 := root129_rup_cert (1700730707948 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082F04AtanValue.lo = N3.frac (850365353973) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G014082F04AtanValue.hi = N3.frac (425182676987) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700730707946 : Int) * 549755813888 = (850365353973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082F04AtanPositive.lo) = q11EdgeS002G014082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700730707948 : Int) * 274877906944 = (425182676987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082F04AtanPositive.hi) = q11EdgeS002G014082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082F04 : EV := ⟨⟨((3667856196471 : Rat) / 549755813888), ((7335712393199 : Rat) / 1099511627776)⟩, ⟨((4245858997879 : Rat) / 2199023255552), ((4245858997953 : Rat) / 2199023255552)⟩, ⟨((850365353973 : Rat) / 549755813888), ((425182676987 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G014082F04AtU_exact : edge q11EdgeS002G014082F04U q11EdgeS002G014082Y = q11EdgeS002G014082F04 := by
  refine q11Edge082_exact q11EdgeS002G014082F04U q11EdgeS002G014082Y q11EdgeS002G014082F04LogArgument q11EdgeS002G014082F04AtanArgument q11EdgeS002G014082F04LogValue q11EdgeS002G014082F04AtanValue q11EdgeS002G014082F04
    q11EdgeS002G014082F04LogArgument_exact q11EdgeS002G014082F04AtanArgument_exact q11EdgeS002G014082F04LogValue_exact q11EdgeS002G014082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F04U = N3.frac (541354036594967959021) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (541354036594967959021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541354036594967959021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082F04LogValue.lo = N3.frac (4245858997879) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082F04LogValue.hi = N3.frac (4245858997953) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245858997879 : Int) * (2199023255552 : Int) = (4245858997879 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) = N3.frac (4245858997879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4245858997953 : Int) * (2199023255552 : Int) = (4245858997953 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) = N3.frac (4245858997953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082F04AtanValue.lo = N3.frac (850365353973) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G014082F04AtanValue.hi = N3.frac (425182676987) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245858997879 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046835742327 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046835742327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (541354036594967959021 : Int) * (2046835742327 : Int) * (172704395696615703266239447040000 : Int) = (1108062791355579165835528651181867 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) - (1 : Rat))) = N3.frac (1108062791355579165835528651181867) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (850365353973 : Int) * (539701236551924072706998272 : Int) = (138077929324212146636015625 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.lo) = N3.frac (138077929324212146636015625) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1108062791355579165835528651181867 : Int) * 539701236551924072706998272 + (138077929324212146636015625 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (1152247728739327052759053651181867 : Int) * 172704395696615703266239447040000 * 539701236551924072706998272 := rfl
  have hBridge57 : ((q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.lo)) = N3.frac (1152247728739327052759053651181867) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4245858997953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046835742401 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) - (1 : Rat)) = N3.frac (2046835742401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (541354036594967959021 : Int) * (2046835742401 : Int) * (172704395696615703266239447040000 : Int) = (1108062791395639364543556280149421 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) - (1 : Rat))) = N3.frac (1108062791395639364543556280149421) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (425182676987 : Int) * (269850618275962036353499136 : Int) = (69038964662187260732734375 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.hi) = N3.frac (69038964662187260732734375) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1108062791395639364543556280149421 : Int) * 269850618275962036353499136 + (69038964662187260732734375 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (1152247728779439211412506280149421 : Int) * 172704395696615703266239447040000 * 269850618275962036353499136 := rfl
  have hBridge77 : ((q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.hi)) = N3.frac (1152247728779439211412506280149421) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7335712392942 : Int) * 172704395696615703266239447040000 ≤ (1152247728739327052759053651181867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153556507780132564937412593057792 rfl
  have hInt80 : (1152247728739327052759053651181867 : Int) * 1099511627776 < ((7335712392942 : Int)+1) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19147887916483138328826853982207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.lo))) = N3.frac (7335712392942) 1099511627776 := root129_rdn_cert (7335712392942 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7335712393199 : Int)-1) * 172704395696615703266239447040000 < (1152247728779439211412506280149421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45016064113376887401982979997695 rfl
  have hInt84 : (1152247728779439211412506280149421 : Int) * 1099511627776 ≤ (7335712393199 : Int) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127688331583238815864256467042304 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.hi))) = N3.frac (7335712393199) 1099511627776 := root129_rup_cert (7335712393199 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082F04.g.lo = N3.frac (3667856196471) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7335712392942 : Int) * 549755813888 = (3667856196471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.lo))) = q11EdgeS002G014082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082F04.g.hi = N3.frac (7335712393199) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7335712393199 : Int) * 1099511627776 = (7335712393199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F04AtanValue.hi))) = q11EdgeS002G014082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082F04.l.lo = N3.frac (4245858997879) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245858997879 : Int) * 2199023255552 = (4245858997879 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.lo) = q11EdgeS002G014082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082F04.l.hi = N3.frac (4245858997953) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4245858997953 : Int) * 2199023255552 = (4245858997953 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F04LogValue.hi) = q11EdgeS002G014082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082F04.a.lo = N3.frac (850365353973) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850365353973 : Int) * 549755813888 = (850365353973 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G014082F04AtanValue.lo = q11EdgeS002G014082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082F04.a.hi = N3.frac (425182676987) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425182676987 : Int) * 274877906944 = (425182676987 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G014082F04AtanValue.hi = q11EdgeS002G014082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082F04_exact : edge (q11EdgeS002G014082X + frequencyEdge 4) q11EdgeS002G014082Y = q11EdgeS002G014082F04 := by
  rw [q11EdgeS002G014082F04U_exact]
  exact q11EdgeS002G014082F04AtU_exact

end Li2Lean.P0.Q11Data
end
