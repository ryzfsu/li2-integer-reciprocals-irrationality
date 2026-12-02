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
def q11EdgeS002G014082F03U : Rat := ((462817170165484314021 : Rat) / 78536866429483645000)
def q11EdgeS002G014082F03LogArgument : Rat := ((214368472745522424968480201827000937188441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082F03AtanArgument : Rat := ((462817170165484314021 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082F03U_exact : q11EdgeS002G014082X + frequencyEdge 3 = q11EdgeS002G014082F03U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 2 + (7 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (462817170165484314021 : Int) * 78536866429483645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G014082X + frequencyEdge 3) = N3.frac (462817170165484314021) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082F03U = N3.frac (462817170165484314021) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462817170165484314021 : Int) * 78536866429483645000 = (462817170165484314021 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X + frequencyEdge 3) = q11EdgeS002G014082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082F03LogArgument_exact : q11EdgeS002G014082F03U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082F03LogArgument := by
  have hBridge1 : q11EdgeS002G014082F03U = N3.frac (462817170165484314021) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462817170165484314021 : Int) * (462817170165484314021 : Int) * (6168039388562555137569341322486025000000 : Int) = (214199732999986863816566139327000937188441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082F03U * q11EdgeS002G014082F03U) = N3.frac (214199732999986863816566139327000937188441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03U ^ 2) = (q11EdgeS002G014082F03U * q11EdgeS002G014082F03U) := pow_two q11EdgeS002G014082F03U
  have hBridge8 : (q11EdgeS002G014082F03U ^ 2) = N3.frac (214199732999986863816566139327000937188441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214199732999986863816566139327000937188441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (214368472745522424968480201827000937188441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082F03U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (214368472745522424968480201827000937188441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082F03LogArgument = N3.frac (214368472745522424968480201827000937188441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214368472745522424968480201827000937188441 : Int) * 6168039388562555137569341322486025000000 = (214368472745522424968480201827000937188441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082F03U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082F03AtanArgument_exact : q11EdgeS002G014082F03U / q11EdgeS002G014082Y = q11EdgeS002G014082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G014082F03U = N3.frac (462817170165484314021) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462817170165484314021 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (462817170165484314021 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082F03U / q11EdgeS002G014082Y) = N3.frac (462817170165484314021) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082F03AtanArgument = N3.frac (462817170165484314021) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (462817170165484314021 : Int) * 12989986356250000000 = (462817170165484314021 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082F03U / q11EdgeS002G014082Y) = q11EdgeS002G014082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082F03LogK : Int := 5
def q11EdgeS002G014082F03LogDown : Rat := ((1194163035265 : Rat) / 1099511627776)
def q11EdgeS002G014082F03LogUp : Rat := ((597081517633 : Rat) / 549755813888)
def q11EdgeS002G014082F03LogY : Rat := ((94651407489 : Rat) / 2293674663041)
theorem q11EdgeS002G014082F03LogK_exact : logRed q11EdgeS002G014082F03LogArgument = q11EdgeS002G014082F03LogK := by
  have hBridge1 : q11EdgeS002G014082F03LogArgument = N3.frac (214368472745522424968480201827000937188441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2271315788630603505456906777441669421161 : Int) * 214368472745522424968480201827000937188441 + (-78938940894961547180862637885398678743810 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082F03LogArgument.num = (214368472745522424968480201827000937188441 : Int) ∧ q11EdgeS002G014082F03LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (2271315788630603505456906777441669421161) (-78938940894961547180862637885398678743810) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 214368472745522424968480201827000937188441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214368472745522424968480201827000937188441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214368472745522424968480201827000937188441 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (214368472745522424968480201827000937188441 : Int) * 1 * (197377260434001764402218922319552800000000 : Int) = (214368472745522424968480201827000937188441 : Int) * 6168039388562555137569341322486025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082F03LogArgument / pow2z (5 : Int)) = N3.frac (214368472745522424968480201827000937188441) (197377260434001764402218922319552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197377260434001764402218922319552800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197377260434001764402218922319552799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214368472745522424968480201827000937188441 : Int) * 3 ≤ (4 : Int) * 197377260434001764402218922319552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146403623499439782703435083797208388434677 rfl
  have hBridge42 : (q11EdgeS002G014082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197377260434001764402218922319552800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197377260434001764402218922319552799999999 rfl
  have hInt45 : (2 : Int) * 197377260434001764402218922319552800000000 ≤ (214368472745522424968480201827000937188441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248350897368563746101002760841897211565323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G014082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214368472745522424968480201827000937188441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G014082F03LogDown_exact : rdn (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK) = q11EdgeS002G014082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogArgument = N3.frac (214368472745522424968480201827000937188441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197377260434001764402218922319552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214368472745522424968480201827000937188441 : Int) * 1 * (197377260434001764402218922319552800000000 : Int) = (214368472745522424968480201827000937188441 : Int) * 6168039388562555137569341322486025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK) = N3.frac (214368472745522424968480201827000937188441) (197377260434001764402218922319552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197377260434001764402218922319552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194163035265 : Int) * 197377260434001764402218922319552800000000 ≤ (214368472745522424968480201827000937188441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126515103685315625500383690910804761737216 rfl
  have hInt18 : (214368472745522424968480201827000937188441 : Int) * 1099511627776 < ((1194163035265 : Int)+1) * 197377260434001764402218922319552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70862156748686138901835231408748038262783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK)) = N3.frac (1194163035265) 1099511627776 := root129_rdn_cert (1194163035265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F03LogDown = N3.frac (1194163035265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194163035265 : Int) * 1099511627776 = (1194163035265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK)) = q11EdgeS002G014082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F03LogUp_exact : rup (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK) = q11EdgeS002G014082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogArgument = N3.frac (214368472745522424968480201827000937188441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197377260434001764402218922319552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214368472745522424968480201827000937188441 : Int) * 1 * (197377260434001764402218922319552800000000 : Int) = (214368472745522424968480201827000937188441 : Int) * 6168039388562555137569341322486025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK) = N3.frac (214368472745522424968480201827000937188441) (197377260434001764402218922319552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197377260434001764402218922319552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194163035266 : Int)-1) * 197377260434001764402218922319552800000000 < (214368472745522424968480201827000937188441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126515103685315625500383690910804761737215 rfl
  have hInt18 : (214368472745522424968480201827000937188441 : Int) * 1099511627776 ≤ (1194163035266 : Int) * 197377260434001764402218922319552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70862156748686138901835231408748038262784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK)) = N3.frac (1194163035266) 1099511627776 := root129_rup_cert (1194163035266 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F03LogUp = N3.frac (597081517633) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194163035266 : Int) * 549755813888 = (597081517633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082F03LogArgument / pow2z q11EdgeS002G014082F03LogK)) = q11EdgeS002G014082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F03LogY_exact : logCoordinate q11EdgeS002G014082F03LogDown = q11EdgeS002G014082F03LogY := by
  have hBridge1 : q11EdgeS002G014082F03LogDown = N3.frac (1194163035265) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1194163035265 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (94651407489 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082F03LogDown - (1 : Rat)) = N3.frac (94651407489) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1194163035265 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2293674663041 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082F03LogDown + (1 : Rat)) = N3.frac (2293674663041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94651407489 : Int) * 1099511627776 * (2293674663041 : Int) = (94651407489 : Int) * 1099511627776 * (2293674663041 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082F03LogDown - (1 : Rat)) / (q11EdgeS002G014082F03LogDown + (1 : Rat))) = N3.frac (94651407489) (2293674663041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082F03LogDown = ((q11EdgeS002G014082F03LogDown - (1 : Rat)) / (q11EdgeS002G014082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082F03LogDown = N3.frac (94651407489) (2293674663041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt23 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94651407489 : Int) * 2293674663041 = (94651407489 : Int) * 2293674663041 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082F03LogDown = q11EdgeS002G014082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082F03LogH0 : Rat := ((1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372 : Rat) / 1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385)
def q11EdgeS002G014082F03LogH1 : Rat := ((295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041 : Rat) / 884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755)
def q11EdgeS002G014082F03LogH2 : Rat := ((11225618170796281508541753963211590631861406355714280706148031537928942191712 : Rat) / 56059811445443474774491437667906212958578234833985623500331435813718222662785)
def q11EdgeS002G014082F03LogH3 : Rat := ((304856591025493741725606227954252240382157747635511 : Rat) / 2131169508777126844273457899268974014903646311467597)
def q11EdgeS002G014082F03LogH4 : Rat := ((57951008059095532332610580 : Rat) / 520833402527748244245400419)
def q11EdgeS002G014082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F03LogP1 : Rat := ((8958888939648725285121 : Rat) / 5260943459876244891367681)
def q11EdgeS002G014082F03LogP2 : Rat := ((80261691032960261284061140848793322743984641 : Rat) / 27677526088014634341213738951545117076670731317761)
def q11EdgeS002G014082F03LogP3 : Rat := ((719055576072690957643976046260140791798071117286678309320369826561 : Rat) / 145609899858294739674003734202353799892410999568793827273588144970696682241)
def q11EdgeS002G014082F03LogP4 : Rat := ((6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881 : Rat) / 766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121)
def q11EdgeS002G014082F03LogP5 : Rat := ((57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601 : Rat) / 4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401)
def q11EdgeS002G014082F03LogP6 : Rat := ((517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721 : Rat) / 21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081)
theorem q11EdgeS002G014082F03LogH6_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 6 0 = q11EdgeS002G014082F03LogH6 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082F03LogH5_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 5 1 = q11EdgeS002G014082F03LogH5 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8958888939648725285121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5260943459876244891367681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH6)) = q11EdgeS002G014082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 5 0 q11EdgeS002G014082F03LogH6 q11EdgeS002G014082F03LogH5 q11EdgeS002G014082F03LogH6_exact hBridge32
theorem q11EdgeS002G014082F03LogH4_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 4 2 = q11EdgeS002G014082F03LogH4 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH4 = N3.frac (57951008059095532332610580) (520833402527748244245400419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57870378058638693805044491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8958888939648725285121 : Int) * (1 : Int) * (57870378058638693805044491 : Int) = (8958888939648725285121 : Int) * 5260943459876244891367681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH5) = N3.frac (8958888939648725285121) (57870378058638693805044491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57870378058638693805044491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520833402527748244245400419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57870378058638693805044491 + (8958888939648725285121 : Int) * 9) * (520833402527748244245400419 : Int) = (57951008059095532332610580 : Int) * 9 * 57870378058638693805044491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH5)) = N3.frac (57951008059095532332610580) (520833402527748244245400419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520833402527748244245400419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520833402527748244245400419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57951008059095532332610580 : Int) * 520833402527748244245400419 = (57951008059095532332610580 : Int) * 520833402527748244245400419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH5)) = q11EdgeS002G014082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 4 1 q11EdgeS002G014082F03LogH5 q11EdgeS002G014082F03LogH4 q11EdgeS002G014082F03LogH5_exact hBridge32
theorem q11EdgeS002G014082F03LogH3_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 3 3 = q11EdgeS002G014082F03LogH3 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH3 = N3.frac (304856591025493741725606227954252240382157747635511) (2131169508777126844273457899268974014903646311467597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F03LogH4 = N3.frac (57951008059095532332610580) (520833402527748244245400419) := rfl
  have hInt19 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520833402527748244245400419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304452786968160977753351128466996287843378044495371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8958888939648725285121 : Int) * (57951008059095532332610580 : Int) * (304452786968160977753351128466996287843378044495371 : Int) = (57686293904680567465014212465136076968529020020 : Int) * 5260943459876244891367681 * 520833402527748244245400419 := rfl
  have hBridge23 : ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH4) = N3.frac (57686293904680567465014212465136076968529020020) (304452786968160977753351128466996287843378044495371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304452786968160977753351128466996287843378044495371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2131169508777126844273457899268974014903646311467597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304452786968160977753351128466996287843378044495371 + (57686293904680567465014212465136076968529020020 : Int) * 7) * (2131169508777126844273457899268974014903646311467597 : Int) = (304856591025493741725606227954252240382157747635511 : Int) * 7 * 304452786968160977753351128466996287843378044495371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH4)) = N3.frac (304856591025493741725606227954252240382157747635511) (2131169508777126844273457899268974014903646311467597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2131169508777126844273457899268974014903646311467597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2131169508777126844273457899268974014903646311467597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304856591025493741725606227954252240382157747635511 : Int) * 2131169508777126844273457899268974014903646311467597 = (304856591025493741725606227954252240382157747635511 : Int) * 2131169508777126844273457899268974014903646311467597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH4)) = q11EdgeS002G014082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 3 2 q11EdgeS002G014082F03LogH4 q11EdgeS002G014082F03LogH3 q11EdgeS002G014082F03LogH4_exact hBridge32
theorem q11EdgeS002G014082F03LogH2_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 2 4 = q11EdgeS002G014082F03LogH2 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH2 = N3.frac (11225618170796281508541753963211590631861406355714280706148031537928942191712) (56059811445443474774491437667906212958578234833985623500331435813718222662785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F03LogH3 = N3.frac (304856591025493741725606227954252240382157747635511) (2131169508777126844273457899268974014903646311467597) := rfl
  have hInt19 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2131169508777126844273457899268974014903646311467597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11211962289088694954898287533581242591715646966797124700066287162743644532557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8958888939648725285121 : Int) * (304856591025493741725606227954252240382157747635511 : Int) * (11211962289088694954898287533581242591715646966797124700066287162743644532557 : Int) = (2731176341517310728693285926069608029151877783431201216348875037059531831 : Int) * 5260943459876244891367681 * 2131169508777126844273457899268974014903646311467597 := rfl
  have hBridge23 : ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH3) = N3.frac (2731176341517310728693285926069608029151877783431201216348875037059531831) (11211962289088694954898287533581242591715646966797124700066287162743644532557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11211962289088694954898287533581242591715646966797124700066287162743644532557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56059811445443474774491437667906212958578234833985623500331435813718222662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11211962289088694954898287533581242591715646966797124700066287162743644532557 + (2731176341517310728693285926069608029151877783431201216348875037059531831 : Int) * 5) * (56059811445443474774491437667906212958578234833985623500331435813718222662785 : Int) = (11225618170796281508541753963211590631861406355714280706148031537928942191712 : Int) * 5 * 11211962289088694954898287533581242591715646966797124700066287162743644532557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH3)) = N3.frac (11225618170796281508541753963211590631861406355714280706148031537928942191712) (56059811445443474774491437667906212958578234833985623500331435813718222662785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56059811445443474774491437667906212958578234833985623500331435813718222662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56059811445443474774491437667906212958578234833985623500331435813718222662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11225618170796281508541753963211590631861406355714280706148031537928942191712 : Int) * 56059811445443474774491437667906212958578234833985623500331435813718222662785 = (11225618170796281508541753963211590631861406355714280706148031537928942191712 : Int) * 56059811445443474774491437667906212958578234833985623500331435813718222662785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH3)) = q11EdgeS002G014082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 2 3 q11EdgeS002G014082F03LogH3 q11EdgeS002G014082F03LogH2 q11EdgeS002G014082F03LogH3_exact hBridge32
theorem q11EdgeS002G014082F03LogH1_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 1 5 = q11EdgeS002G014082F03LogH1 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH1 = N3.frac (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041) (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F03LogH2 = N3.frac (11225618170796281508541753963211590631861406355714280706148031537928942191712) (56059811445443474774491437667906212958578234833985623500331435813718222662785) := rfl
  have hInt19 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56059811445443474774491437667906212958578234833985623500331435813718222662785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (294927498385801307359197526582985006918200762554908214038006491297868851459574691446604501908310451585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8958888939648725285121 : Int) * (11225618170796281508541753963211590631861406355714280706148031537928942191712 : Int) * (294927498385801307359197526582985006918200762554908214038006491297868851459574691446604501908310451585 : Int) = (100569066471066561577714249797911061565097045258699192247717497340482070146374907422724293843117152 : Int) * 5260943459876244891367681 * 56059811445443474774491437667906212958578234833985623500331435813718222662785 := rfl
  have hBridge23 : ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH2) = N3.frac (100569066471066561577714249797911061565097045258699192247717497340482070146374907422724293843117152) (294927498385801307359197526582985006918200762554908214038006491297868851459574691446604501908310451585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (294927498385801307359197526582985006918200762554908214038006491297868851459574691446604501908310451585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 294927498385801307359197526582985006918200762554908214038006491297868851459574691446604501908310451585 + (100569066471066561577714249797911061565097045258699192247717497340482070146374907422724293843117152 : Int) * 3) * (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 : Int) = (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041 : Int) * 3 * 294927498385801307359197526582985006918200762554908214038006491297868851459574691446604501908310451585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH2)) = N3.frac (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041) (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041 : Int) * 884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 = (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041 : Int) * 884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH2)) = q11EdgeS002G014082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 1 4 q11EdgeS002G014082F03LogH2 q11EdgeS002G014082F03LogH1 q11EdgeS002G014082F03LogH2_exact hBridge32
theorem q11EdgeS002G014082F03LogH0_exact : hsum (q11EdgeS002G014082F03LogY ^ 2) 0 6 = q11EdgeS002G014082F03LogH0 := by
  have hBridge1 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt2 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge6 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge8 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F03LogH0 = N3.frac (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372) (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F03LogH1 = N3.frac (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041) (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755) := rfl
  have hInt19 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8958888939648725285121 : Int) * (295229205585214507043930669332378740102896053690684311614749643789890297670013816168872674789839803041 : Int) * (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) = (881641888192885973222507555769577931867264982055543935324841572465772767465311340008594679046733722294712732826895735950987 : Int) * 5260943459876244891367681 * 884782495157403922077592579748955020754602287664724642114019473893606554378724074339813505724931354755 := rfl
  have hBridge23 : ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH1) = N3.frac (881641888192885973222507555769577931867264982055543935324841572465772767465311340008594679046733722294712732826895735950987) (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 + (881641888192885973222507555769577931867264982055543935324841572465772767465311340008594679046733722294712732826895735950987 : Int) * 1) * (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) = (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372 : Int) * 1 * 1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH1)) = N3.frac (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372) (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372 : Int) * 1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 = (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372 : Int) * 1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F03LogY ^ 2) * q11EdgeS002G014082F03LogH1)) = q11EdgeS002G014082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 0 5 q11EdgeS002G014082F03LogH1 q11EdgeS002G014082F03LogH0 q11EdgeS002G014082F03LogH1_exact hBridge32
theorem q11EdgeS002G014082F03LogP0_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F03LogP0 := by
  have hBridge1 : q11EdgeS002G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082F03LogP1_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F03LogP1 := by
  have hBridge1 : q11EdgeS002G014082F03LogP1 = N3.frac (8958888939648725285121) (5260943459876244891367681) := rfl
  have hBridge2 : q11EdgeS002G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt4 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge8 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge10 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8958888939648725285121 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 1 * 5260943459876244891367681 := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogP0 * (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8958888939648725285121 : Int) * 5260943459876244891367681 = (8958888939648725285121 : Int) * 5260943459876244891367681 := rfl
  have hBridge19 : (q11EdgeS002G014082F03LogP0 * (q11EdgeS002G014082F03LogY ^ 2)) = q11EdgeS002G014082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 0 q11EdgeS002G014082F03LogP0 q11EdgeS002G014082F03LogP1 q11EdgeS002G014082F03LogP0_exact hBridge19
theorem q11EdgeS002G014082F03LogP2_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F03LogP2 := by
  have hBridge1 : q11EdgeS002G014082F03LogP2 = N3.frac (80261691032960261284061140848793322743984641) (27677526088014634341213738951545117076670731317761) := rfl
  have hBridge2 : q11EdgeS002G014082F03LogP1 = N3.frac (8958888939648725285121) (5260943459876244891367681) := rfl
  have hBridge3 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt4 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge8 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge10 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge9.trans hBridge8
  have hInt11 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27677526088014634341213738951545117076670731317761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8958888939648725285121 : Int) * (8958888939648725285121 : Int) * (27677526088014634341213738951545117076670731317761 : Int) = (80261691032960261284061140848793322743984641 : Int) * 5260943459876244891367681 * 5260943459876244891367681 := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogP1 * (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (80261691032960261284061140848793322743984641) (27677526088014634341213738951545117076670731317761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27677526088014634341213738951545117076670731317761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27677526088014634341213738951545117076670731317761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80261691032960261284061140848793322743984641 : Int) * 27677526088014634341213738951545117076670731317761 = (80261691032960261284061140848793322743984641 : Int) * 27677526088014634341213738951545117076670731317761 := rfl
  have hBridge19 : (q11EdgeS002G014082F03LogP1 * (q11EdgeS002G014082F03LogY ^ 2)) = q11EdgeS002G014082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 1 q11EdgeS002G014082F03LogP1 q11EdgeS002G014082F03LogP2 q11EdgeS002G014082F03LogP1_exact hBridge19
theorem q11EdgeS002G014082F03LogP3_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F03LogP3 := by
  have hBridge1 : q11EdgeS002G014082F03LogP3 = N3.frac (719055576072690957643976046260140791798071117286678309320369826561) (145609899858294739674003734202353799892410999568793827273588144970696682241) := rfl
  have hBridge2 : q11EdgeS002G014082F03LogP2 = N3.frac (80261691032960261284061140848793322743984641) (27677526088014634341213738951545117076670731317761) := rfl
  have hBridge3 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt4 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge8 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge10 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge9.trans hBridge8
  have hInt11 : (27677526088014634341213738951545117076670731317761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145609899858294739674003734202353799892410999568793827273588144970696682241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80261691032960261284061140848793322743984641 : Int) * (8958888939648725285121 : Int) * (145609899858294739674003734202353799892410999568793827273588144970696682241 : Int) = (719055576072690957643976046260140791798071117286678309320369826561 : Int) * 27677526088014634341213738951545117076670731317761 * 5260943459876244891367681 := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogP2 * (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (719055576072690957643976046260140791798071117286678309320369826561) (145609899858294739674003734202353799892410999568793827273588144970696682241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145609899858294739674003734202353799892410999568793827273588144970696682241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145609899858294739674003734202353799892410999568793827273588144970696682241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (719055576072690957643976046260140791798071117286678309320369826561 : Int) * 145609899858294739674003734202353799892410999568793827273588144970696682241 = (719055576072690957643976046260140791798071117286678309320369826561 : Int) * 145609899858294739674003734202353799892410999568793827273588144970696682241 := rfl
  have hBridge19 : (q11EdgeS002G014082F03LogP2 * (q11EdgeS002G014082F03LogY ^ 2)) = q11EdgeS002G014082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 2 q11EdgeS002G014082F03LogP2 q11EdgeS002G014082F03LogP3 q11EdgeS002G014082F03LogP2_exact hBridge19
theorem q11EdgeS002G014082F03LogP4_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F03LogP4 := by
  have hBridge1 : q11EdgeS002G014082F03LogP4 = N3.frac (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881) (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121) := rfl
  have hBridge2 : q11EdgeS002G014082F03LogP3 = N3.frac (719055576072690957643976046260140791798071117286678309320369826561) (145609899858294739674003734202353799892410999568793827273588144970696682241) := rfl
  have hBridge3 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt4 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge8 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge10 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge9.trans hBridge8
  have hInt11 : (145609899858294739674003734202353799892410999568793827273588144970696682241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (719055576072690957643976046260140791798071117286678309320369826561 : Int) * (8958888939648725285121 : Int) * (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 : Int) = (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881 : Int) * 145609899858294739674003734202353799892410999568793827273588144970696682241 * 5260943459876244891367681 := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogP3 * (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881) (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881 : Int) * 766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 = (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881 : Int) * 766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 := rfl
  have hBridge19 : (q11EdgeS002G014082F03LogP3 * (q11EdgeS002G014082F03LogY ^ 2)) = q11EdgeS002G014082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 3 q11EdgeS002G014082F03LogP3 q11EdgeS002G014082F03LogP4 q11EdgeS002G014082F03LogP3_exact hBridge19
theorem q11EdgeS002G014082F03LogP5_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F03LogP5 := by
  have hBridge1 : q11EdgeS002G014082F03LogP5 = N3.frac (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601) (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401) := rfl
  have hBridge2 : q11EdgeS002G014082F03LogP4 = N3.frac (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881) (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121) := rfl
  have hBridge3 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt4 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge8 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge10 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge9.trans hBridge8
  have hInt11 : (766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6441939047470373614007535847740234551240645375091800381241117264675554456247950043898881 : Int) * (8958888939648725285121 : Int) * (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 : Int) = (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601 : Int) * 766045450352730668465448120994766251735586396246514841657159717656802211583310886874297407554053121 * 5260943459876244891367681 := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogP4 * (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601) (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601 : Int) * 4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 = (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601 : Int) * 4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 := rfl
  have hBridge19 : (q11EdgeS002G014082F03LogP4 * (q11EdgeS002G014082F03LogY ^ 2)) = q11EdgeS002G014082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 4 q11EdgeS002G014082F03LogP4 q11EdgeS002G014082F03LogP5 q11EdgeS002G014082F03LogP4_exact hBridge19
theorem q11EdgeS002G014082F03LogP6_exact : (q11EdgeS002G014082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F03LogP6 := by
  have hBridge1 : q11EdgeS002G014082F03LogP6 = N3.frac (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721) (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081) := rfl
  have hBridge2 : q11EdgeS002G014082F03LogP5 = N3.frac (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601) (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401) := rfl
  have hBridge3 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hInt4 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge8 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge10 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge9.trans hBridge8
  have hInt11 : (4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57712616482273574846031889645513409358643358680928439700337506748373620539147163775898462937477325043217849601 : Int) * (8958888939648725285121 : Int) * (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 : Int) = (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721 : Int) * 4030121802001151065479031613024262176261538845260488520567157485440915401549075015309971780937598348644097937725736616582401 * 5260943459876244891367681 := rfl
  have hBridge15 : (q11EdgeS002G014082F03LogP5 * (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721) (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721 : Int) * 21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 = (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721 : Int) * 21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 := rfl
  have hBridge19 : (q11EdgeS002G014082F03LogP5 * (q11EdgeS002G014082F03LogY ^ 2)) = q11EdgeS002G014082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03LogY ^ 2) 5 q11EdgeS002G014082F03LogP5 q11EdgeS002G014082F03LogP6 q11EdgeS002G014082F03LogP5_exact hBridge19
def q11EdgeS002G014082F03LogPositive : QI := ⟨((487676747939 : Rat) / 137438953472), ((1950706991757 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082F03LogPositive_exact : logPos q11EdgeS002G014082F03LogArgument q11EdgeS002G014082F03LogK = q11EdgeS002G014082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082F03LogArgument q11EdgeS002G014082F03LogK q11EdgeS002G014082F03LogDown q11EdgeS002G014082F03LogUp q11EdgeS002G014082F03LogY q11EdgeS002G014082F03LogH0 q11EdgeS002G014082F03LogP6 q11EdgeS002G014082F03LogPositive
    q11EdgeS002G014082F03LogDown_exact q11EdgeS002G014082F03LogUp_exact q11EdgeS002G014082F03LogY_exact q11EdgeS002G014082F03LogH0_exact q11EdgeS002G014082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03LogDown = N3.frac (1194163035265) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082F03LogUp = N3.frac (597081517633) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082F03LogY = N3.frac (94651407489) (2293674663041) := rfl
  have hBridge7 : q11EdgeS002G014082F03LogH0 = N3.frac (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372) (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385) := rfl
  have hBridge8 : q11EdgeS002G014082F03LogP6 = N3.frac (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721) (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1194163035265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194163035264 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2293674663041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293674663040 rfl
  have hInt15 : (0 : Int) * 2293674663041 ≤ (94651407489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94651407489 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G014082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94651407489 : Int) * (1552478535658636046182649678570110515792559720407343624353680473467218202363859192234347730340022097950272418757235493120175372 : Int) * (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) = (146944278496551577409177797648074401286045539890643390456746354751048122755219699450791631406535720118355906366348743626451575182314160908 : Int) * 2293674663041 * 1551596893770443160209427171014340937860692455425288080418355631894752429596393880894339135660975364227977706024408597384224385 := rfl
  have hBridge21 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0) = N3.frac (146944278496551577409177797648074401286045539890643390456746354751048122755219699450791631406535720118355906366348743626451575182314160908) (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (146944278496551577409177797648074401286045539890643390456746354751048122755219699450791631406535720118355906366348743626451575182314160908 : Int) * (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) = (293888556993103154818355595296148802572091079781286780913492709502096245510439398901583262813071440236711812732697487252903150364628321816 : Int) * 1 * 3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) = N3.frac (293888556993103154818355595296148802572091079781286780913492709502096245510439398901583262813071440236711812732697487252903150364628321816) (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48631047423646556823843154687331411237761252101270909090741547162890874927893237183447002769694905490353811087992310276839764737937540542852127404909068029768321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94651407489 : Int) * (517040921481229452842645573070774685365073164236994131287920536284441390152817680632411519960365269210052718642898356468725221086721 : Int) * (48631047423646556823843154687331411237761252101270909090741547162890874927893237183447002769694905490353811087992310276839764737937540542852127404909068029768321 : Int) = (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * 2293674663041 * 21202242936742622448995813477721004447950642474749668867609935637728613461492626703670312582096313924573296041629948082629596918797950321684924782081 := rfl
  have hBridge31 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) = N3.frac (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569) (48631047423646556823843154687331411237761252101270909090741547162890874927893237183447002769694905490353811087992310276839764737937540542852127404909068029768321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2293674663041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94651407489 : Int) * (94651407489 : Int) * (5260943459876244891367681 : Int) = (8958888939648725285121 : Int) * 2293674663041 * 2293674663041 := rfl
  have hBridge36 : (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) = N3.frac (8958888939648725285121) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G014082F03LogY ^ 2) = (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogY) := pow_two q11EdgeS002G014082F03LogY
  have hBridge38 : (q11EdgeS002G014082F03LogY ^ 2) = N3.frac (8958888939648725285121) (5260943459876244891367681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5260943459876244891367681 - (8958888939648725285121 : Int) * 1) * (5260943459876244891367681 : Int) = (5251984570936596166082560 : Int) * 1 * 5260943459876244891367681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2)) = N3.frac (5251984570936596166082560) (5260943459876244891367681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48631047423646556823843154687331411237761252101270909090741547162890874927893237183447002769694905490353811087992310276839764737937540542852127404909068029768321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5260943459876244891367681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48548233351187871164519682167852384529448807961831088511776343772146083830245822348427459813322634800564501631382869903189660626679077606131882486951090019368960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5251984570936596166082560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * 5260943459876244891367681 * (48548233351187871164519682167852384529448807961831088511776343772146083830245822348427459813322634800564501631382869903189660626679077606131882486951090019368960 : Int) = (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * 48631047423646556823843154687331411237761252101270909090741547162890874927893237183447002769694905490353811087992310276839764737937540542852127404909068029768321 * (5251984570936596166082560 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))) = N3.frac (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569) (48548233351187871164519682167852384529448807961831088511776343772146083830245822348427459813322634800564501631382869903189660626679077606131882486951090019368960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48548233351187871164519682167852384529448807961831088511776343772146083830245822348427459813322634800564501631382869903189660626679077606131882486951090019368960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * (24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 : Int) = (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * 1 * 48548233351187871164519682167852384529448807961831088511776343772146083830245822348427459813322634800564501631382869903189660626679077606131882486951090019368960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2)))) = N3.frac (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569) (24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G014082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G014082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G014082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G014082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((597081517633 : Int) * 1099511627776 - (1194163035265 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G014082F03LogUp - q11EdgeS002G014082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194163035265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1194163035265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1194163035265 : Int) = (1 : Int) * 1099511627776 * (1194163035265 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G014082F03LogUp - q11EdgeS002G014082F03LogDown) / q11EdgeS002G014082F03LogDown) = N3.frac (1) (1194163035265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((293888556993103154818355595296148802572091079781286780913492709502096245510439398901583262813071440236711812732697487252903150364628321816 : Int) * 24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 - (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * 3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785) * (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) = (154349816690259822357683985212118011257075094383477740549455467890865211754000364880700010170959210176676597048658585841972495434777793863119716264483299275788083 : Int) * 3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 * 24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) = N3.frac (154349816690259822357683985212118011257075094383477740549455467890865211754000364880700010170959210176676597048658585841972495434777793863119716264483299275788083) (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G014082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((154349816690259822357683985212118011257075094383477740549455467890865211754000364880700010170959210176676597048658585841972495434777793863119716264483299275788083 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960) * (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 : Int) = (126498813579266149622561643897766494265339877563627521276971293902329770078333950085819589335445095729684361103202352487336963796503895676624805439845480567458467676247620960807 : Int) * 1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogK : Rat) * L2.lo)) = N3.frac (126498813579266149622561643897766494265339877563627521276971293902329770078333950085819589335445095729684361103202352487336963796503895676624805439845480567458467676247620960807) (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((293888556993103154818355595296148802572091079781286780913492709502096245510439398901583262813071440236711812732697487252903150364628321816 : Int) * 24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 + (48938650947607902405717755533523819781395304796494353289034531063310072030091978271062245996506390225283885007441239414129689985450844777853569 : Int) * 3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785) * (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) = (154349816690259829894236231143734981737609446546145986884332406550995618265318148630451102805123863920262480510642680535690786580728663639091974023913395065237709 : Int) * 3558858482494383487498601045467948332826315687096528550203925564297500911330624810389037604711566855359009009970395545326564300274010454785 * 24274116675593935582259841083926192264724403980915544255888171886073041915122911174213729906661317400282250815691434951594830313339538803065941243475545009684480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) = N3.frac (154349816690259829894236231143734981737609446546145986884332406550995618265318148630451102805123863920262480510642680535690786580728663639091974023913395065237709) (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194163035265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((154349816690259829894236231143734981737609446546145986884332406550995618265318148630451102805123863920262480510642680535690786580728663639091974023913395065237709 : Int) * 1194163035265 + (1 : Int) * 1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960) * (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) = (154349816691825032407480961059381846770419558249770357994655745745185048478896502461229494296079856757295476878687173953858306508573699600407097095100714024480973 : Int) * 1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 * 1194163035265 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogUp - q11EdgeS002G014082F03LogDown) / q11EdgeS002G014082F03LogDown)) = N3.frac (154349816691825032407480961059381846770419558249770357994655745745185048478896502461229494296079856757295476878687173953858306508573699600407097095100714024480973) (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G014082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((154349816691825032407480961059381846770419558249770357994655745745185048478896502461229494296079856757295476878687173953858306508573699600407097095100714024480973 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960) * (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 : Int) = (126498813579296003635225342299548863892577474126654029636253199522656237997939454765626634418728385970595676369698881023389562323226557804952201651493527770291133641876017659353 : Int) * 1869106984020733039834007763462316804383779106530496907703389235227624227464464160414457202812921439821733312808240491272801934127144487836077475747616965745704960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogUp - q11EdgeS002G014082F03LogDown) / q11EdgeS002G014082F03LogDown)) + ((q11EdgeS002G014082F03LogK : Rat) * L2.hi)) = N3.frac (126498813579296003635225342299548863892577474126654029636253199522656237997939454765626634418728385970595676369698881023389562323226557804952201651493527770291133641876017659353) (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901413983512 : Int) * 35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 ≤ (126498813579266149622561643897766494265339877563627521276971293902329770078333950085819589335445095729684361103202352487336963796503895676624805439845480567458467676247620960807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19083538585679949752253341982195608100605730264474579761946696666242183603105169454826376956933960398125922472651939001194208832126354684746282361474045275301894264361668575232 rfl
  have hInt114 : (126498813579266149622561643897766494265339877563627521276971293902329770078333950085819589335445095729684361103202352487336963796503895676624805439845480567458467676247620960807 : Int) * 1099511627776 < ((3901413983512 : Int)+1) * 35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16566847919842454724561076113628000381445720589454880910496487904597206721763302843117829334511226976403597806435899958934612238108792559441596738326388183898105735638331424767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogK : Rat) * L2.lo))) = N3.frac (3901413983512) 1099511627776 := root129_rdn_cert (3901413983512 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901413983514 : Int)-1) * 35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 < (126498813579296003635225342299548863892577474126654029636253199522656237997939454765626634418728385970595676369698881023389562323226557804952201651493527770291133641876017659353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16257986139665892683501812428884142937813462562264206157861286917495547542866514270310109990944211346313729521991007712519058987215216365398594859901805829855215011738500988927 rfl
  have hInt118 : (126498813579296003635225342299548863892577474126654029636253199522656237997939454765626634418728385970595676369698881023389562323226557804952201651493527770291133641876017659353 : Int) * 1099511627776 ≤ (3901413983514 : Int) * 35650386505522404476814418095823608482051450853929460672443184570839390324868472297944206291445187374529520279087838960128821070235147244187879099800433459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19392400365856511793312605666939465544237988291665254514581897653343842782001958027634096300500976028215790757096831247609762083019930878789284239898627629344784988261499011072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogUp - q11EdgeS002G014082F03LogDown) / q11EdgeS002G014082F03LogDown)) + ((q11EdgeS002G014082F03LogK : Rat) * L2.hi))) = N3.frac (3901413983514) 1099511627776 := root129_rup_cert (3901413983514 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G014082F03LogPositive.lo = N3.frac (487676747939) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G014082F03LogPositive.hi = N3.frac (1950706991757) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901413983512 : Int) * 137438953472 = (487676747939 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogK : Rat) * L2.lo))) = q11EdgeS002G014082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901413983514 : Int) * 549755813888 = (1950706991757 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F03LogY * q11EdgeS002G014082F03LogP6) / ((1 : Rat) - (q11EdgeS002G014082F03LogY ^ 2))))) + ((q11EdgeS002G014082F03LogUp - q11EdgeS002G014082F03LogDown) / q11EdgeS002G014082F03LogDown)) + ((q11EdgeS002G014082F03LogK : Rat) * L2.hi))) = q11EdgeS002G014082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G014082F03LogValue : QI := ⟨((487676747939 : Rat) / 137438953472), ((1950706991757 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082F03LogValue_exact : logI q11EdgeS002G014082F03LogArgument = q11EdgeS002G014082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082F03LogArgument q11EdgeS002G014082F03LogK q11EdgeS002G014082F03LogPositive q11EdgeS002G014082F03LogValue q11EdgeS002G014082F03LogK_exact q11EdgeS002G014082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03LogArgument = N3.frac (214368472745522424968480201827000937188441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (214368472745522424968480201827000937188441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214368472745522424968480201827000937188440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F03LogPositive.lo = N3.frac (487676747939) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G014082F03LogPositive.hi = N3.frac (1950706991757) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G014082F03LogValue.lo = N3.frac (487676747939) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G014082F03LogValue.hi = N3.frac (1950706991757) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487676747939 : Int) * 137438953472 = (487676747939 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G014082F03LogPositive.lo = q11EdgeS002G014082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1950706991757 : Int) * 549755813888 = (1950706991757 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G014082F03LogPositive.hi = q11EdgeS002G014082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082F03AtanMagnitude : Rat := ((462817170165484314021 : Rat) / 12989986356250000000)
def q11EdgeS002G014082F03AtanReduced : Rat := ((12989986356250000000 : Rat) / 462817170165484314021)
def q11EdgeS002G014082F03AtanRatio : Rat := ((12989986356250000000 : Rat) / 462817170165484314021)
def q11EdgeS002G014082F03AtanDown : Rat := ((30860222921 : Rat) / 1099511627776)
def q11EdgeS002G014082F03AtanUp : Rat := ((15430111461 : Rat) / 549755813888)
def q11EdgeS002G014082F03AtanIndex : Nat := 0
theorem q11EdgeS002G014082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082F03AtanArgument = q11EdgeS002G014082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082F03AtanArgument = N3.frac (462817170165484314021) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (462817170165484314021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462817170165484314021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082F03AtanMagnitude = N3.frac (462817170165484314021) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462817170165484314021 : Int) * 12989986356250000000 = (462817170165484314021 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082F03AtanArgument = q11EdgeS002G014082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082F03AtanMagnitude = q11EdgeS002G014082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G014082F03AtanMagnitude = N3.frac (462817170165484314021) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (462817170165484314021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449827183809234314020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (462817170165484314021 : Int) = (12989986356250000000 : Int) * 1 * (462817170165484314021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082F03AtanMagnitude) = N3.frac (12989986356250000000) (462817170165484314021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082F03AtanReduced = N3.frac (12989986356250000000) (462817170165484314021) := rfl
  have hInt14 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 462817170165484314021 = (12989986356250000000 : Int) * 462817170165484314021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082F03AtanMagnitude) = q11EdgeS002G014082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082F03AtanIndex_exact : atIdx q11EdgeS002G014082F03AtanReduced = q11EdgeS002G014082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G014082F03AtanReduced = N3.frac (12989986356250000000) (462817170165484314021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (462817170165484314021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462817170165484314020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 462817170165484314021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358897279315484314020 rfl
  have hBridge13 : q11EdgeS002G014082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082F03AtanIndex]
theorem q11EdgeS002G014082F03AtanRatio_exact : (q11EdgeS002G014082F03AtanReduced - (q11EdgeS002G014082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082F03AtanReduced * ((q11EdgeS002G014082F03AtanIndex : Rat) / 4)) = q11EdgeS002G014082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G014082F03AtanReduced = N3.frac (12989986356250000000) (462817170165484314021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 462817170165484314021) * (462817170165484314021 : Int) = (12989986356250000000 : Int) * 462817170165484314021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082F03AtanReduced - ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (462817170165484314021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 462817170165484314021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082F03AtanReduced * ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082F03AtanReduced * ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (462817170165484314021 : Int) = (12989986356250000000 : Int) * 462817170165484314021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F03AtanReduced - ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F03AtanReduced * ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (462817170165484314021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082F03AtanRatio = N3.frac (12989986356250000000) (462817170165484314021) := rfl
  have hInt35 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (462817170165484314021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 462817170165484314021 = (12989986356250000000 : Int) * 462817170165484314021 := rfl
  have hBridge38 : ((q11EdgeS002G014082F03AtanReduced - ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F03AtanReduced * ((q11EdgeS002G014082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082F03AtanDown_exact : rdn q11EdgeS002G014082F03AtanRatio = q11EdgeS002G014082F03AtanDown := by
  have hBridge1 : q11EdgeS002G014082F03AtanRatio = N3.frac (12989986356250000000) (462817170165484314021) := rfl
  have hInt2 : 0 < (462817170165484314021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30860222921 : Int) * 462817170165484314021 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375232140583174124659 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((30860222921 : Int)+1) * 462817170165484314021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87585029582310189361 rfl
  have hBridge5 : (rdn q11EdgeS002G014082F03AtanRatio) = N3.frac (30860222921) 1099511627776 := root129_rdn_cert (30860222921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30860222921 : Int) * 1099511627776 = (30860222921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082F03AtanRatio) = q11EdgeS002G014082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082F03AtanUp_exact : rup q11EdgeS002G014082F03AtanRatio = q11EdgeS002G014082F03AtanUp := by
  have hBridge1 : q11EdgeS002G014082F03AtanRatio = N3.frac (12989986356250000000) (462817170165484314021) := rfl
  have hInt2 : 0 < (462817170165484314021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30860222922 : Int)-1) * 462817170165484314021 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375232140583174124658 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (30860222922 : Int) * 462817170165484314021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87585029582310189362 rfl
  have hBridge5 : (rup q11EdgeS002G014082F03AtanRatio) = N3.frac (30860222922) 1099511627776 := root129_rup_cert (30860222922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F03AtanUp = N3.frac (15430111461) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30860222922 : Int) * 549755813888 = (15430111461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082F03AtanRatio) = q11EdgeS002G014082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082F03AtanH0 : Rat := ((813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G014082F03AtanH1 : Rat := ((224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G014082F03AtanH2 : Rat := ((111248769462986946651966742536875686004603447459756249901663045185891345663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G014082F03AtanH3 : Rat := ((13145460658528913679243035596985735889803690301245 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G014082F03AtanH4 : Rat := ((1208146621412028781619797 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G014082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F03AtanP1 : Rat := ((952353358733813772241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082F03AtanP2 : Rat := ((906976919891576184819209722886566222162081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082F03AtanP3 : Rat := ((863762515952791730446563791398694080117327291446207113520593521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082F03AtanP4 : Rat := ((822607133216010604117110906293780851256976412525891436527784896181708363682234250561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082F03AtanP5 : Rat := ((783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082F03AtanP6 : Rat := ((746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082F03AtanH6_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 6 0 = q11EdgeS002G014082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082F03AtanH5_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 5 1 = q11EdgeS002G014082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-952353358733813772241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH6)) = q11EdgeS002G014082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F03AtanDown ^ 2) 5 0 q11EdgeS002G014082F03AtanH6 q11EdgeS002G014082F03AtanH5 q11EdgeS002G014082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_853aa7eb4e112ec2 : q11EdgeS002G014082F03AtanH4 = N3.frac (1208146621412028781619797) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanH4_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 4 2 = q11EdgeS002G014082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH4 = N3.frac (1208146621412028781619797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_853aa7eb4e112ec2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-952353358733813772241 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-86577578066710342931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH5) = N3.frac (-86577578066710342931) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-86577578066710342931 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208146621412028781619797 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH5)) = N3.frac (1208146621412028781619797) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208146621412028781619797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208146621412028781619797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH5)) = q11EdgeS002G014082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F03AtanDown ^ 2) 4 1 q11EdgeS002G014082F03AtanH5 q11EdgeS002G014082F03AtanH4 q11EdgeS002G014082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ee8ac3557c6832a : q11EdgeS002G014082F03AtanH3 = N3.frac (13145460658528913679243035596985735889803690301245) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanH3_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 3 3 = q11EdgeS002G014082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH3 = N3.frac (13145460658528913679243035596985735889803690301245) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ee8ac3557c6832a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F03AtanH4 = N3.frac (1208146621412028781619797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_853aa7eb4e112ec2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-952353358733813772241 : Int) * (1208146621412028781619797 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1150582492744654941446842494401612442814655077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH4) = N3.frac (-1150582492744654941446842494401612442814655077) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1150582492744654941446842494401612442814655077 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13145460658528913679243035596985735889803690301245 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH4)) = N3.frac (13145460658528913679243035596985735889803690301245) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13145460658528913679243035596985735889803690301245 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13145460658528913679243035596985735889803690301245 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH4)) = q11EdgeS002G014082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F03AtanDown ^ 2) 3 2 q11EdgeS002G014082F03AtanH4 q11EdgeS002G014082F03AtanH3 q11EdgeS002G014082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c78e58b5e32fa93 : q11EdgeS002G014082F03AtanH2 = N3.frac (111248769462986946651966742536875686004603447459756249901663045185891345663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanH2_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 2 4 = q11EdgeS002G014082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH2 = N3.frac (111248769462986946651966742536875686004603447459756249901663045185891345663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c78e58b5e32fa93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F03AtanH3 = N3.frac (13145460658528913679243035596985735889803690301245) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ee8ac3557c6832a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-952353358733813772241 : Int) * (13145460658528913679243035596985735889803690301245 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-12519123610253222356200001985636098505607608681548891999629099108740045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH3) = N3.frac (-12519123610253222356200001985636098505607608681548891999629099108740045) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-12519123610253222356200001985636098505607608681548891999629099108740045 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111248769462986946651966742536875686004603447459756249901663045185891345663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH3)) = N3.frac (111248769462986946651966742536875686004603447459756249901663045185891345663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111248769462986946651966742536875686004603447459756249901663045185891345663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111248769462986946651966742536875686004603447459756249901663045185891345663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH3)) = q11EdgeS002G014082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F03AtanDown ^ 2) 2 3 q11EdgeS002G014082F03AtanH3 q11EdgeS002G014082F03AtanH2 q11EdgeS002G014082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e6fe930b11fd7dc : q11EdgeS002G014082F03AtanH1 = N3.frac (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanH1_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 1 5 = q11EdgeS002G014082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH1 = N3.frac (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e6fe930b11fd7dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F03AtanH2 = N3.frac (111248769462986946651966742536875686004603447459756249901663045185891345663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c78e58b5e32fa93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-952353358733813772241 : Int) * (111248769462986946651966742536875686004603447459756249901663045185891345663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-105948139253079354530971203709337339097699277840188139927092953646004601752462949786921685140783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH2) = N3.frac (-105948139253079354530971203709337339097699277840188139927092953646004601752462949786921685140783) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-105948139253079354530971203709337339097699277840188139927092953646004601752462949786921685140783 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH2)) = N3.frac (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH2)) = q11EdgeS002G014082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F03AtanDown ^ 2) 1 4 q11EdgeS002G014082F03AtanH2 q11EdgeS002G014082F03AtanH1 q11EdgeS002G014082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5725b3a99d614b1a : q11EdgeS002G014082F03AtanH0 = N3.frac (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanH0_exact : hsum (-q11EdgeS002G014082F03AtanDown ^ 2) 0 6 = q11EdgeS002G014082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge8 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (-952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F03AtanH0 = N3.frac (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5725b3a99d614b1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F03AtanH1 = N3.frac (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e6fe930b11fd7dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-952353358733813772241 : Int) * (224172690632442479296946307944093634694186275569608352704512275867687066605214794802624097443199697 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-213491614860202746646699595264602365091926578026887340750655293947894309151205447886860492907926795692854858888638210977 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH1) = N3.frac (-213491614860202746646699595264602365091926578026887340750655293947894309151205447886860492907926795692854858888638210977) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-213491614860202746646699595264602365091926578026887340750655293947894309151205447886860492907926795692854858888638210977 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH1)) = N3.frac (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F03AtanDown ^ 2)) * q11EdgeS002G014082F03AtanH1)) = q11EdgeS002G014082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F03AtanDown ^ 2) 0 5 q11EdgeS002G014082F03AtanH1 q11EdgeS002G014082F03AtanH0 q11EdgeS002G014082F03AtanH1_exact hBridge33
theorem q11EdgeS002G014082F03AtanP0_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16403927bb9659b1 : q11EdgeS002G014082F03AtanP1 = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanP1_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP1 = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16403927bb9659b1
  have hBridge2 : q11EdgeS002G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge10 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (952353358733813772241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03AtanP0 * (q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (952353358733813772241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (952353358733813772241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F03AtanP0 * (q11EdgeS002G014082F03AtanDown ^ 2)) = q11EdgeS002G014082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03AtanDown ^ 2) 0 q11EdgeS002G014082F03AtanP0 q11EdgeS002G014082F03AtanP1 q11EdgeS002G014082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d1770f6d164991d : q11EdgeS002G014082F03AtanP2 = N3.frac (906976919891576184819209722886566222162081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanP2_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP2 = N3.frac (906976919891576184819209722886566222162081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d1770f6d164991d
  have hBridge2 : q11EdgeS002G014082F03AtanP1 = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16403927bb9659b1
  have hBridge3 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge10 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (952353358733813772241 : Int) * (952353358733813772241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (906976919891576184819209722886566222162081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03AtanP1 * (q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (906976919891576184819209722886566222162081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906976919891576184819209722886566222162081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (906976919891576184819209722886566222162081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F03AtanP1 * (q11EdgeS002G014082F03AtanDown ^ 2)) = q11EdgeS002G014082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03AtanDown ^ 2) 1 q11EdgeS002G014082F03AtanP1 q11EdgeS002G014082F03AtanP2 q11EdgeS002G014082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16f129b29c20b2a2 : q11EdgeS002G014082F03AtanP3 = N3.frac (863762515952791730446563791398694080117327291446207113520593521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanP3_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP3 = N3.frac (863762515952791730446563791398694080117327291446207113520593521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16f129b29c20b2a2
  have hBridge2 : q11EdgeS002G014082F03AtanP2 = N3.frac (906976919891576184819209722886566222162081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d1770f6d164991d
  have hBridge3 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge10 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906976919891576184819209722886566222162081 : Int) * (952353358733813772241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (863762515952791730446563791398694080117327291446207113520593521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03AtanP2 * (q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (863762515952791730446563791398694080117327291446207113520593521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (863762515952791730446563791398694080117327291446207113520593521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (863762515952791730446563791398694080117327291446207113520593521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F03AtanP2 * (q11EdgeS002G014082F03AtanDown ^ 2)) = q11EdgeS002G014082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03AtanDown ^ 2) 2 q11EdgeS002G014082F03AtanP2 q11EdgeS002G014082F03AtanP3 q11EdgeS002G014082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d2c2b4a38954aec8 : q11EdgeS002G014082F03AtanP4 = N3.frac (822607133216010604117110906293780851256976412525891436527784896181708363682234250561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanP4_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP4 = N3.frac (822607133216010604117110906293780851256976412525891436527784896181708363682234250561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2c2b4a38954aec8
  have hBridge2 : q11EdgeS002G014082F03AtanP3 = N3.frac (863762515952791730446563791398694080117327291446207113520593521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16f129b29c20b2a2
  have hBridge3 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge10 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (863762515952791730446563791398694080117327291446207113520593521 : Int) * (952353358733813772241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (822607133216010604117110906293780851256976412525891436527784896181708363682234250561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03AtanP3 * (q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (822607133216010604117110906293780851256976412525891436527784896181708363682234250561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (822607133216010604117110906293780851256976412525891436527784896181708363682234250561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (822607133216010604117110906293780851256976412525891436527784896181708363682234250561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F03AtanP3 * (q11EdgeS002G014082F03AtanDown ^ 2)) = q11EdgeS002G014082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03AtanDown ^ 2) 3 q11EdgeS002G014082F03AtanP3 q11EdgeS002G014082F03AtanP4 q11EdgeS002G014082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a5459bbb1d6fe46 : q11EdgeS002G014082F03AtanP5 = N3.frac (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanP5_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP5 = N3.frac (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a5459bbb1d6fe46
  have hBridge2 : q11EdgeS002G014082F03AtanP4 = N3.frac (822607133216010604117110906293780851256976412525891436527784896181708363682234250561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2c2b4a38954aec8
  have hBridge3 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge10 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (822607133216010604117110906293780851256976412525891436527784896181708363682234250561 : Int) * (952353358733813772241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03AtanP4 * (q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F03AtanP4 * (q11EdgeS002G014082F03AtanDown ^ 2)) = q11EdgeS002G014082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03AtanDown ^ 2) 4 q11EdgeS002G014082F03AtanP4 q11EdgeS002G014082F03AtanP5 q11EdgeS002G014082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d108a4f8f642ef0 : q11EdgeS002G014082F03AtanP6 = N3.frac (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanP6_exact : (q11EdgeS002G014082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G014082F03AtanP6 = N3.frac (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d108a4f8f642ef0
  have hBridge2 : q11EdgeS002G014082F03AtanP5 = N3.frac (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a5459bbb1d6fe46
  have hBridge3 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30860222921 : Int) * (30860222921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952353358733813772241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F03AtanDown ^ 2) = (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanDown) := pow_two q11EdgeS002G014082F03AtanDown
  have hBridge10 : (q11EdgeS002G014082F03AtanDown ^ 2) = N3.frac (952353358733813772241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (783412666236661481692134748171539967692681602414879959264263564300023592004385005201781574277178980477201 : Int) * (952353358733813772241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F03AtanP5 * (q11EdgeS002G014082F03AtanDown ^ 2)) = N3.frac (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F03AtanP5 * (q11EdgeS002G014082F03AtanDown ^ 2)) = q11EdgeS002G014082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F03AtanDown ^ 2) 5 q11EdgeS002G014082F03AtanP5 q11EdgeS002G014082F03AtanP6 q11EdgeS002G014082F03AtanP5_exact hBridge19
def q11EdgeS002G014082F03AtanSeries : QI := ⟨((394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Rat) / (4095 * 2 ^ 520)), ((394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G014082F03AtanShifted : QI := ⟨((394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Rat) / (4095 * 2 ^ 520)), ((394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G014082F03AtanPositive : QI := ⟨((413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937 : Rat) / (78105926513671875 * 2 ^ 520)), ((413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G014082F03AtanValue : QI := ⟨((424064175749 : Rat) / 274877906944), ((848128351499 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_691e5c09c96cc6df : q11EdgeS002G014082F03AtanSeries.lo = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c371e1a53a0ea9b : q11EdgeS002G014082F03AtanSeries.hi = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanSeries_exact : atser q11EdgeS002G014082F03AtanRatio = q11EdgeS002G014082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082F03AtanRatio q11EdgeS002G014082F03AtanDown q11EdgeS002G014082F03AtanUp q11EdgeS002G014082F03AtanH0 q11EdgeS002G014082F03AtanP6 q11EdgeS002G014082F03AtanSeries
    q11EdgeS002G014082F03AtanDown_exact q11EdgeS002G014082F03AtanUp_exact q11EdgeS002G014082F03AtanH0_exact q11EdgeS002G014082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03AtanDown = N3.frac (30860222921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082F03AtanUp = N3.frac (15430111461) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082F03AtanH0 = N3.frac (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5725b3a99d614b1a
  have hBridge7 : q11EdgeS002G014082F03AtanP6 = N3.frac (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d108a4f8f642ef0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30860222921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30860222921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (30860222921 : Int) * (813195219982516002994967839585684138048765398163178519200907042016356106626153770860451425790335490106616644312526822202463 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (25095385766952077574874611170839980780478638156147013036458670102023462778602750577578284982582041832067979700573544525959740375254423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanH0) = N3.frac (25095385766952077574874611170839980780478638156147013036458670102023462778602750577578284982582041832067979700573544525959740375254423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30860222921 : Int) * (746085683965096788631264108740300207639169157135297794049228252875078048428450381162796636725813569218543055374847360107177441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) = N3.frac (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) / (13 : Rat)) = N3.frac (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((25095385766952077574874611170839980780478638156147013036458670102023462778602750577578284982582041832067979700573544525959740375254423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanH0) - ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) / (13 : Rat))) = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((25095385766952077574874611170839980780478638156147013036458670102023462778602750577578284982582041832067979700573544525959740375254423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23024370525329642080502028865752048904207347320422967682078731131736267739775612481271323401147662301170902455704236749255858281362325161 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (394399977489151916872064701429963706897404946065719918966889941879921368462485685400552456123391484210114084119231911364185225104486545260828158037068634839539 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanH0) + ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) / (13 : Rat))) = N3.frac (394399977489151916872064701429963706897404946065719918966889941879921368462485685400552456123391484210114084119231911364185225104486545260828158037068634839539) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15430111461 : Int) * 1099511627776 - (30860222921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082F03AtanUp - q11EdgeS002G014082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((394399977489151916872064701429963706897404946065719918966889941879921368462485685400552456123391484210114084119231911364185225104486545260828158037068634839539 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanH0) + ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F03AtanUp - q11EdgeS002G014082F03AtanDown)) = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082F03AtanSeries.lo = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_691e5c09c96cc6df
  have hBridge52 : q11EdgeS002G014082F03AtanSeries.hi = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c371e1a53a0ea9b
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanH0) - ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) / (13 : Rat))) = q11EdgeS002G014082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanH0) + ((q11EdgeS002G014082F03AtanDown * q11EdgeS002G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F03AtanUp - q11EdgeS002G014082F03AtanDown)) = q11EdgeS002G014082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eef7a24a405d5cb1 : q11EdgeS002G014082F03AtanShifted.lo = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf5f6ed7a1631e25 : q11EdgeS002G014082F03AtanShifted.hi = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanShifted_exact : atanS q11EdgeS002G014082F03AtanReduced = q11EdgeS002G014082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082F03AtanReduced q11EdgeS002G014082F03AtanRatio q11EdgeS002G014082F03AtanIndex q11EdgeS002G014082F03AtanSeries q11EdgeS002G014082F03AtanShifted
    q11EdgeS002G014082F03AtanIndex_exact q11EdgeS002G014082F03AtanRatio_exact q11EdgeS002G014082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03AtanSeries.lo = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_691e5c09c96cc6df
  have hBridge5 : q11EdgeS002G014082F03AtanSeries.hi = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c371e1a53a0ea9b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082F03AtanSeries.lo) = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082F03AtanSeries.hi) = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082F03AtanShifted.lo = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eef7a24a405d5cb1
  have hBridge17 : q11EdgeS002G014082F03AtanShifted.hi = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf5f6ed7a1631e25
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082F03AtanSeries.lo) = q11EdgeS002G014082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082F03AtanSeries.hi) = q11EdgeS002G014082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f19d1d4e44f5989 : q11EdgeS002G014082F03AtanPositive.lo = N3.frac (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c31912c95efaec45 : q11EdgeS002G014082F03AtanPositive.hi = N3.frac (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F03AtanPositive_exact : atanP q11EdgeS002G014082F03AtanMagnitude = q11EdgeS002G014082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082F03AtanMagnitude q11EdgeS002G014082F03AtanReduced q11EdgeS002G014082F03AtanShifted q11EdgeS002G014082F03AtanPositive
    q11EdgeS002G014082F03AtanReduced_exact q11EdgeS002G014082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03AtanMagnitude = N3.frac (462817170165484314021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (462817170165484314021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449827183809234314020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082F03AtanShifted.lo = N3.frac (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eef7a24a405d5cb1
  have hBridge24 : q11EdgeS002G014082F03AtanShifted.hi = N3.frac (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf5f6ed7a1631e25
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (394399977501935477185608689617471347553407962087760428361102998742689616212151582671019396337784137702159083741131402647127385225243404721234843565397893110259 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F03AtanShifted.hi) = N3.frac (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (394399977489151916857559347999006032386688667880296128157239313068054898822776084787558607447332848346913150376508884114447556557392876108796967319810369988109 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F03AtanShifted.lo) = N3.frac (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082F03AtanPositive.lo = N3.frac (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f19d1d4e44f5989
  have hBridge46 : q11EdgeS002G014082F03AtanPositive.hi = N3.frac (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c31912c95efaec45
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F03AtanShifted.hi) = q11EdgeS002G014082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F03AtanShifted.lo) = q11EdgeS002G014082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082F03AtanValue_exact : atanI q11EdgeS002G014082F03AtanArgument = q11EdgeS002G014082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082F03AtanArgument q11EdgeS002G014082F03AtanMagnitude q11EdgeS002G014082F03AtanPositive q11EdgeS002G014082F03AtanValue
    q11EdgeS002G014082F03AtanMagnitude_exact q11EdgeS002G014082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03AtanArgument = N3.frac (462817170165484314021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (462817170165484314021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462817170165484314021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F03AtanPositive.lo = N3.frac (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f19d1d4e44f5989
  have hBridge10 : q11EdgeS002G014082F03AtanPositive.hi = N3.frac (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c31912c95efaec45
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1696256702996 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136579046128056957606688657611746463029119347850174882683036726149551741015490328658694772934763712869750153336011780026916978538235268417986906536865230283646613522703450112 rfl
  have hInt13 : (413593289756949424811955642584945844651386749683812702372577423483347591525563517122227066287019808127665409562930718567804169847005259712916996988544645504499157007270374937 : Int) * 1099511627776 < ((1696256702996 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131511644658637061547391578558433907537423635720752123575644836897521616910052517386245047626727837600907466094035389788737914772872745273080699872704664116353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G014082F03AtanPositive.lo) = N3.frac (1696256702996) 1099511627776 := root129_rdn_cert (1696256702996 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1696256702998 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136579047906100426283437282775455520438225742256292013779378520531921950050541077473611402429117087641575618566744381039204248275803453128562885612045693456898041201645584383 rfl
  have hInt17 : (413593289757193251876437906296189520496034090527739324062672553060218544256086651688474487308109071913768670322015308707942031092269710051215659414496309900082905378673693159 : Int) * 1099511627776 ≤ (1696256702998 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131511642880593592870642953394724850128317241314634992479303042515151407875001768571328418132374462829082000863302788776450645035304560562504720797524200943101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G014082F03AtanPositive.hi) = N3.frac (1696256702998) 1099511627776 := root129_rup_cert (1696256702998 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082F03AtanValue.lo = N3.frac (424064175749) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G014082F03AtanValue.hi = N3.frac (848128351499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696256702996 : Int) * 274877906944 = (424064175749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082F03AtanPositive.lo) = q11EdgeS002G014082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696256702998 : Int) * 549755813888 = (848128351499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082F03AtanPositive.hi) = q11EdgeS002G014082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082F03 : EV := ⟨⟨((2648324283585 : Rat) / 549755813888), ((2648324283589 : Rat) / 549755813888)⟩, ⟨((487676747939 : Rat) / 274877906944), ((1950706991757 : Rat) / 1099511627776)⟩, ⟨((424064175749 : Rat) / 274877906944), ((848128351499 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G014082F03AtU_exact : edge q11EdgeS002G014082F03U q11EdgeS002G014082Y = q11EdgeS002G014082F03 := by
  refine q11Edge082_exact q11EdgeS002G014082F03U q11EdgeS002G014082Y q11EdgeS002G014082F03LogArgument q11EdgeS002G014082F03AtanArgument q11EdgeS002G014082F03LogValue q11EdgeS002G014082F03AtanValue q11EdgeS002G014082F03
    q11EdgeS002G014082F03LogArgument_exact q11EdgeS002G014082F03AtanArgument_exact q11EdgeS002G014082F03LogValue_exact q11EdgeS002G014082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F03U = N3.frac (462817170165484314021) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (462817170165484314021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462817170165484314021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082F03LogValue.lo = N3.frac (487676747939) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G014082F03LogValue.hi = N3.frac (1950706991757) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (487676747939 : Int) * (274877906944 : Int) = (487676747939 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) = N3.frac (487676747939) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1950706991757 : Int) * (1099511627776 : Int) = (1950706991757 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) = N3.frac (1950706991757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082F03AtanValue.lo = N3.frac (424064175749) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G014082F03AtanValue.hi = N3.frac (848128351499) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((487676747939 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212798840995 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) - (1 : Rat)) = N3.frac (212798840995) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4317609892415392581655986176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462817170165484314021 : Int) * (212798840995 : Int) * (4317609892415392581655986176000 : Int) = (19697391480760150875304285618179 : Int) * 78536866429483645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) - (1 : Rat))) = N3.frac (19697391480760150875304285618179) (4317609892415392581655986176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (424064175749 : Int) * (269850618275962036353499136 : Int) = (68857348214423901557265625 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.lo) = N3.frac (68857348214423901557265625) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4317609892415392581655986176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4317609892415392581655986176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((19697391480760150875304285618179 : Int) * 269850618275962036353499136 + (68857348214423901557265625 : Int) * 4317609892415392581655986176000) * (4317609892415392581655986176000 : Int) = (20799109052190933300220535618179 : Int) * 4317609892415392581655986176000 * 269850618275962036353499136 := rfl
  have hBridge57 : ((q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.lo)) = N3.frac (20799109052190933300220535618179) (4317609892415392581655986176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1950706991757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851195363981 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) - (1 : Rat)) = N3.frac (851195363981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462817170165484314021 : Int) * (851195363981 : Int) * (86352197848307851633119723520000 : Int) = (393947829615665834676251196677601 : Int) * 78536866429483645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) - (1 : Rat))) = N3.frac (393947829615665834676251196677601) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (848128351499 : Int) * (539701236551924072706998272 : Int) = (137714696429010177943984375 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.hi) = N3.frac (137714696429010177943984375) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((393947829615665834676251196677601 : Int) * 539701236551924072706998272 + (137714696429010177943984375 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (415982181044307463147288696677601 : Int) * 86352197848307851633119723520000 * 539701236551924072706998272 := rfl
  have hBridge77 : ((q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.hi)) = N3.frac (415982181044307463147288696677601) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4317609892415392581655986176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5296648567170 : Int) * 4317609892415392581655986176000 ≤ (20799109052190933300220535618179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3982643992898412362851265019904 rfl
  have hInt80 : (20799109052190933300220535618179 : Int) * 1099511627776 < ((5296648567170 : Int)+1) * 4317609892415392581655986176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334965899516980218804721156095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.lo))) = N3.frac (5296648567170) 1099511627776 := root129_rdn_cert (5296648567170 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5296648567178 : Int)-1) * 86352197848307851633119723520000 < (415982181044307463147288696677601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12625637137843864288211685605375 rfl
  have hInt84 : (415982181044307463147288696677601 : Int) * 1099511627776 ≤ (5296648567178 : Int) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73726560710463987344908037914624 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.hi))) = N3.frac (5296648567178) 1099511627776 := root129_rup_cert (5296648567178 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082F03.g.lo = N3.frac (2648324283585) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5296648567170 : Int) * 549755813888 = (2648324283585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.lo))) = q11EdgeS002G014082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082F03.g.hi = N3.frac (2648324283589) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5296648567178 : Int) * 549755813888 = (2648324283589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F03AtanValue.hi))) = q11EdgeS002G014082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082F03.l.lo = N3.frac (487676747939) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (487676747939 : Int) * 274877906944 = (487676747939 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.lo) = q11EdgeS002G014082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082F03.l.hi = N3.frac (1950706991757) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1950706991757 : Int) * 1099511627776 = (1950706991757 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F03LogValue.hi) = q11EdgeS002G014082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082F03.a.lo = N3.frac (424064175749) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424064175749 : Int) * 274877906944 = (424064175749 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G014082F03AtanValue.lo = q11EdgeS002G014082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082F03.a.hi = N3.frac (848128351499) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848128351499 : Int) * 549755813888 = (848128351499 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G014082F03AtanValue.hi = q11EdgeS002G014082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082F03_exact : edge (q11EdgeS002G014082X + frequencyEdge 3) q11EdgeS002G014082Y = q11EdgeS002G014082F03 := by
  rw [q11EdgeS002G014082F03U_exact]
  exact q11EdgeS002G014082F03AtU_exact

end Li2Lean.P0.Q11Data
end
