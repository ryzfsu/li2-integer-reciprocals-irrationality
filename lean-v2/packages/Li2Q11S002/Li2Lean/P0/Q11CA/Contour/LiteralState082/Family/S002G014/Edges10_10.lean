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
def q11EdgeS002G014082F01U : Rat := ((305743437306517024021 : Rat) / 78536866429483645000)
def q11EdgeS002G014082F01LogArgument : Rat := ((93647789201539667092250948868690291008441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082F01AtanArgument : Rat := ((305743437306517024021 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082F01U_exact : q11EdgeS002G014082X + frequencyEdge 1 = q11EdgeS002G014082F01U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 2 + (3 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (305743437306517024021 : Int) * 78536866429483645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G014082X + frequencyEdge 1) = N3.frac (305743437306517024021) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082F01U = N3.frac (305743437306517024021) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305743437306517024021 : Int) * 78536866429483645000 = (305743437306517024021 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X + frequencyEdge 1) = q11EdgeS002G014082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082F01LogArgument_exact : q11EdgeS002G014082F01U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082F01LogArgument := by
  have hBridge1 : q11EdgeS002G014082F01U = N3.frac (305743437306517024021) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305743437306517024021 : Int) * (305743437306517024021 : Int) * (6168039388562555137569341322486025000000 : Int) = (93479049456004105940336886368690291008441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082F01U * q11EdgeS002G014082F01U) = N3.frac (93479049456004105940336886368690291008441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01U ^ 2) = (q11EdgeS002G014082F01U * q11EdgeS002G014082F01U) := pow_two q11EdgeS002G014082F01U
  have hBridge8 : (q11EdgeS002G014082F01U ^ 2) = N3.frac (93479049456004105940336886368690291008441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93479049456004105940336886368690291008441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (93647789201539667092250948868690291008441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082F01U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (93647789201539667092250948868690291008441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082F01LogArgument = N3.frac (93647789201539667092250948868690291008441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93647789201539667092250948868690291008441 : Int) * 6168039388562555137569341322486025000000 = (93647789201539667092250948868690291008441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082F01U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082F01AtanArgument_exact : q11EdgeS002G014082F01U / q11EdgeS002G014082Y = q11EdgeS002G014082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G014082F01U = N3.frac (305743437306517024021) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305743437306517024021 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (305743437306517024021 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082F01U / q11EdgeS002G014082Y) = N3.frac (305743437306517024021) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082F01AtanArgument = N3.frac (305743437306517024021) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305743437306517024021 : Int) * 12989986356250000000 = (305743437306517024021 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082F01U / q11EdgeS002G014082Y) = q11EdgeS002G014082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082F01LogK : Int := 4
def q11EdgeS002G014082F01LogDown : Rat := ((130418814351 : Rat) / 137438953472)
def q11EdgeS002G014082F01LogUp : Rat := ((1043350514809 : Rat) / 1099511627776)
def q11EdgeS002G014082F01LogY : Rat := ((-7020139121 : Rat) / 267857767823)
theorem q11EdgeS002G014082F01LogK_exact : logRed q11EdgeS002G014082F01LogArgument = q11EdgeS002G014082F01LogK := by
  have hBridge1 : q11EdgeS002G014082F01LogArgument = N3.frac (93647789201539667092250948868690291008441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1910728013722793135581121587693561201161 : Int) * 93647789201539667092250948868690291008441 + (-29010102396944833144159701161024068677998 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082F01LogArgument.num = (93647789201539667092250948868690291008441 : Int) ∧ q11EdgeS002G014082F01LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (1910728013722793135581121587693561201161) (-29010102396944833144159701161024068677998) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93647789201539667092250948868690291008441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93647789201539667092250948868690291008441 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93647789201539667092250948868690291008441 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (93647789201539667092250948868690291008441 : Int) * 1 * (98688630217000882201109461159776400000000 : Int) = (93647789201539667092250948868690291008441 : Int) * 6168039388562555137569341322486025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082F01LogArgument / pow2z (4 : Int)) = N3.frac (93647789201539667092250948868690291008441) (98688630217000882201109461159776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98688630217000882201109461159776400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98688630217000882201109461159776399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93647789201539667092250948868690291008441 : Int) * 3 ≤ (4 : Int) * 98688630217000882201109461159776400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113811153263384527527684998033034726974677 rfl
  have hBridge42 : (q11EdgeS002G014082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98688630217000882201109461159776400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98688630217000882201109461159776399999999 rfl
  have hInt45 : (2 : Int) * 98688630217000882201109461159776400000000 ≤ (93647789201539667092250948868690291008441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83566107170617236874533924286518073025323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G014082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93647789201539667092250948868690291008441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G014082F01LogDown_exact : rdn (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK) = q11EdgeS002G014082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogArgument = N3.frac (93647789201539667092250948868690291008441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98688630217000882201109461159776400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93647789201539667092250948868690291008441 : Int) * 1 * (98688630217000882201109461159776400000000 : Int) = (93647789201539667092250948868690291008441 : Int) * 6168039388562555137569341322486025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK) = N3.frac (93647789201539667092250948868690291008441) (98688630217000882201109461159776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98688630217000882201109461159776400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043350514808 : Int) * 98688630217000882201109461159776400000000 ≤ (93647789201539667092250948868690291008441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4379491716261056682019865729169266057216 rfl
  have hInt18 : (93647789201539667092250948868690291008441 : Int) * 1099511627776 < ((1043350514808 : Int)+1) * 98688630217000882201109461159776400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94309138500739825519089595430607133942783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK)) = N3.frac (1043350514808) 1099511627776 := root129_rdn_cert (1043350514808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F01LogDown = N3.frac (130418814351) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043350514808 : Int) * 137438953472 = (130418814351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK)) = q11EdgeS002G014082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F01LogUp_exact : rup (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK) = q11EdgeS002G014082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogArgument = N3.frac (93647789201539667092250948868690291008441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98688630217000882201109461159776400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93647789201539667092250948868690291008441 : Int) * 1 * (98688630217000882201109461159776400000000 : Int) = (93647789201539667092250948868690291008441 : Int) * 6168039388562555137569341322486025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK) = N3.frac (93647789201539667092250948868690291008441) (98688630217000882201109461159776400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98688630217000882201109461159776400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043350514809 : Int)-1) * 98688630217000882201109461159776400000000 < (93647789201539667092250948868690291008441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4379491716261056682019865729169266057215 rfl
  have hInt18 : (93647789201539667092250948868690291008441 : Int) * 1099511627776 ≤ (1043350514809 : Int) * 98688630217000882201109461159776400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94309138500739825519089595430607133942784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK)) = N3.frac (1043350514809) 1099511627776 := root129_rup_cert (1043350514809 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F01LogUp = N3.frac (1043350514809) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043350514809 : Int) * 1099511627776 = (1043350514809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082F01LogArgument / pow2z q11EdgeS002G014082F01LogK)) = q11EdgeS002G014082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F01LogY_exact : logCoordinate q11EdgeS002G014082F01LogDown = q11EdgeS002G014082F01LogY := by
  have hBridge1 : q11EdgeS002G014082F01LogDown = N3.frac (130418814351) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((130418814351 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-7020139121 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082F01LogDown - (1 : Rat)) = N3.frac (-7020139121) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((130418814351 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (267857767823 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082F01LogDown + (1 : Rat)) = N3.frac (267857767823) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7020139121 : Int) * 137438953472 * (267857767823 : Int) = (-7020139121 : Int) * 137438953472 * (267857767823 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082F01LogDown - (1 : Rat)) / (q11EdgeS002G014082F01LogDown + (1 : Rat))) = N3.frac (-7020139121) (267857767823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082F01LogDown = ((q11EdgeS002G014082F01LogDown - (1 : Rat)) / (q11EdgeS002G014082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082F01LogDown = N3.frac (-7020139121) (267857767823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt23 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7020139121 : Int) * 267857767823 = (-7020139121 : Int) * 267857767823 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082F01LogDown = q11EdgeS002G014082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082F01LogH0 : Rat := ((6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652 : Rat) / 6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785)
def q11EdgeS002G014082F01LogH1 : Rat := ((30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187 : Rat) / 91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665)
def q11EdgeS002G014082F01LogH2 : Rat := ((256077750772869388852985106549932701410510160365073357515818282976576352 : Rat) / 1279760528149425749252252694143674982292027418066457104689573845944121385)
def q11EdgeS002G014082F01LogH3 : Rat := ((509899120583722773427101058412277237256273728815 : Rat) / 3567386923108028039450066473912386611291267057013)
def q11EdgeS002G014082F01LogH4 : Rat := ((789669162793825667626388 : Rat) / 7103030594528897241773571)
def q11EdgeS002G014082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F01LogP1 : Rat := ((49282353278194652641 : Rat) / 71747783783120174159329)
def q11EdgeS002G014082F01LogP2 : Rat := ((2428750344636783225724553304046648274881 : Rat) / 5147744477789362250288696210551784431877730241)
def q11EdgeS002G014082F01LogP3 : Rat := ((119694532508926966192575063489400850713672651483821680610721 : Rat) / 369339257763182034416234543764408364297843410697390217803628815568289)
def q11EdgeS002G014082F01LogP4 : Rat := ((5898828236573293293469369849463434584123908586371734081834033575197373335564161 : Rat) / 26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081)
def q11EdgeS002G014082F01LogP5 : Rat := ((290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201 : Rat) / 1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649)
def q11EdgeS002G014082F01LogP6 : Rat := ((14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841 : Rat) / 136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521)
theorem q11EdgeS002G014082F01LogH6_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 6 0 = q11EdgeS002G014082F01LogH6 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082F01LogH5_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 5 1 = q11EdgeS002G014082F01LogH5 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49282353278194652641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 71747783783120174159329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH6)) = q11EdgeS002G014082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 5 0 q11EdgeS002G014082F01LogH6 q11EdgeS002G014082F01LogH5 q11EdgeS002G014082F01LogH6_exact hBridge32
theorem q11EdgeS002G014082F01LogH4_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 4 2 = q11EdgeS002G014082F01LogH4 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH4 = N3.frac (789669162793825667626388) (7103030594528897241773571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (789225621614321915752619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49282353278194652641 : Int) * (1 : Int) * (789225621614321915752619 : Int) = (49282353278194652641 : Int) * 71747783783120174159329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH5) = N3.frac (49282353278194652641) (789225621614321915752619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (789225621614321915752619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7103030594528897241773571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 789225621614321915752619 + (49282353278194652641 : Int) * 9) * (7103030594528897241773571 : Int) = (789669162793825667626388 : Int) * 9 * 789225621614321915752619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH5)) = N3.frac (789669162793825667626388) (7103030594528897241773571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7103030594528897241773571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7103030594528897241773571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (789669162793825667626388 : Int) * 7103030594528897241773571 = (789669162793825667626388 : Int) * 7103030594528897241773571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH5)) = q11EdgeS002G014082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 4 1 q11EdgeS002G014082F01LogH5 q11EdgeS002G014082F01LogH4 q11EdgeS002G014082F01LogH5_exact hBridge32
theorem q11EdgeS002G014082F01LogH3_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 3 3 = q11EdgeS002G014082F01LogH3 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH3 = N3.frac (509899120583722773427101058412277237256273728815) (3567386923108028039450066473912386611291267057013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F01LogH4 = N3.frac (789669162793825667626388) (7103030594528897241773571) := rfl
  have hInt19 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7103030594528897241773571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509626703301146862778580924844626658755895293859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49282353278194652641 : Int) * (789669162793825667626388 : Int) * (509626703301146862778580924844626658755895293859 : Int) = (38916754653701521217161938235796928625490708 : Int) * 71747783783120174159329 * 7103030594528897241773571 := rfl
  have hBridge23 : ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH4) = N3.frac (38916754653701521217161938235796928625490708) (509626703301146862778580924844626658755895293859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509626703301146862778580924844626658755895293859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3567386923108028039450066473912386611291267057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 509626703301146862778580924844626658755895293859 + (38916754653701521217161938235796928625490708 : Int) * 7) * (3567386923108028039450066473912386611291267057013 : Int) = (509899120583722773427101058412277237256273728815 : Int) * 7 * 509626703301146862778580924844626658755895293859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH4)) = N3.frac (509899120583722773427101058412277237256273728815) (3567386923108028039450066473912386611291267057013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3567386923108028039450066473912386611291267057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3567386923108028039450066473912386611291267057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (509899120583722773427101058412277237256273728815 : Int) * 3567386923108028039450066473912386611291267057013 = (509899120583722773427101058412277237256273728815 : Int) * 3567386923108028039450066473912386611291267057013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH4)) = q11EdgeS002G014082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 3 2 q11EdgeS002G014082F01LogH4 q11EdgeS002G014082F01LogH3 q11EdgeS002G014082F01LogH4_exact hBridge32
theorem q11EdgeS002G014082F01LogH2_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 2 4 = q11EdgeS002G014082F01LogH2 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH2 = N3.frac (256077750772869388852985106549932701410510160365073357515818282976576352) (1279760528149425749252252694143674982292027418066457104689573845944121385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F01LogH3 = N3.frac (509899120583722773427101058412277237256273728815) (3567386923108028039450066473912386611291267057013) := rfl
  have hInt19 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3567386923108028039450066473912386611291267057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255952105629885149850450538828734996458405483613291420937914769188824277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49282353278194652641 : Int) * (509899120583722773427101058412277237256273728815 : Int) * (255952105629885149850450538828734996458405483613291420937914769188824277 : Int) = (25129028596847800506913544239540990420935350356387315580702757550415 : Int) * 71747783783120174159329 * 3567386923108028039450066473912386611291267057013 := rfl
  have hBridge23 : ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH3) = N3.frac (25129028596847800506913544239540990420935350356387315580702757550415) (255952105629885149850450538828734996458405483613291420937914769188824277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255952105629885149850450538828734996458405483613291420937914769188824277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1279760528149425749252252694143674982292027418066457104689573845944121385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255952105629885149850450538828734996458405483613291420937914769188824277 + (25129028596847800506913544239540990420935350356387315580702757550415 : Int) * 5) * (1279760528149425749252252694143674982292027418066457104689573845944121385 : Int) = (256077750772869388852985106549932701410510160365073357515818282976576352 : Int) * 5 * 255952105629885149850450538828734996458405483613291420937914769188824277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH3)) = N3.frac (256077750772869388852985106549932701410510160365073357515818282976576352) (1279760528149425749252252694143674982292027418066457104689573845944121385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1279760528149425749252252694143674982292027418066457104689573845944121385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1279760528149425749252252694143674982292027418066457104689573845944121385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256077750772869388852985106549932701410510160365073357515818282976576352 : Int) * 1279760528149425749252252694143674982292027418066457104689573845944121385 = (256077750772869388852985106549932701410510160365073357515818282976576352 : Int) * 1279760528149425749252252694143674982292027418066457104689573845944121385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH3)) = q11EdgeS002G014082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 2 3 q11EdgeS002G014082F01LogH3 q11EdgeS002G014082F01LogH2 q11EdgeS002G014082F01LogH3_exact hBridge32
theorem q11EdgeS002G014082F01LogH1_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 1 5 = q11EdgeS002G014082F01LogH1 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH1 = N3.frac (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187) (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F01LogH2 = N3.frac (256077750772869388852985106549932701410510160365073357515818282976576352) (1279760528149425749252252694143674982292027418066457104689573845944121385) := rfl
  have hInt19 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1279760528149425749252252694143674982292027418066457104689573845944121385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49282353278194652641 : Int) * (256077750772869388852985106549932701410510160365073357515818282976576352 : Int) * (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) = (12620114180274032969694046043554544649761261424021798885352548148102200406261957784054945632 : Int) * 71747783783120174159329 * 1279760528149425749252252694143674982292027418066457104689573845944121385 := rfl
  have hBridge23 : ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH2) = N3.frac (12620114180274032969694046043554544649761261424021798885352548148102200406261957784054945632) (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 + (12620114180274032969694046043554544649761261424021798885352548148102200406261957784054945632 : Int) * 3) * (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) = (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187 : Int) * 3 * 91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH2)) = N3.frac (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187) (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187 : Int) * 91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 = (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187 : Int) * 91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH2)) = q11EdgeS002G014082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 1 4 q11EdgeS002G014082F01LogH2 q11EdgeS002G014082F01LogH1 q11EdgeS002G014082F01LogH2_exact hBridge32
theorem q11EdgeS002G014082F01LogH0_exact : hsum (q11EdgeS002G014082F01LogY ^ 2) 0 6 = q11EdgeS002G014082F01LogH0 := by
  have hBridge1 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt2 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge6 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge8 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F01LogH0 = N3.frac (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652) (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F01LogH1 = N3.frac (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187) (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665) := rfl
  have hInt19 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49282353278194652641 : Int) * (30619280670125833339161758880913594006114070747650510341770984062288129370850961824034690329187 : Int) * (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) = (1508990207109338023182680436818831356294351962118489913158441173110414683344938268983154688266762378273179408932867 : Int) * 71747783783120174159329 * 91819981667836677918576194504610118384392928458679465628656894542420081511334099598751906150665 := rfl
  have hBridge23 : ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH1) = N3.frac (1508990207109338023182680436818831356294351962118489913158441173110414683344938268983154688266762378273179408932867) (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 + (1508990207109338023182680436818831356294351962118489913158441173110414683344938268983154688266762378273179408932867 : Int) * 1) * (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) = (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652 : Int) * 1 * 6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH1)) = N3.frac (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652) (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652 : Int) * 6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 = (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652 : Int) * 6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F01LogY ^ 2) * q11EdgeS002G014082F01LogH1)) = q11EdgeS002G014082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 0 5 q11EdgeS002G014082F01LogH1 q11EdgeS002G014082F01LogH0 q11EdgeS002G014082F01LogH1_exact hBridge32
theorem q11EdgeS002G014082F01LogP0_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F01LogP0 := by
  have hBridge1 : q11EdgeS002G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082F01LogP1_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F01LogP1 := by
  have hBridge1 : q11EdgeS002G014082F01LogP1 = N3.frac (49282353278194652641) (71747783783120174159329) := rfl
  have hBridge2 : q11EdgeS002G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt4 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge8 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge10 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (49282353278194652641 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 1 * 71747783783120174159329 := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogP0 * (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49282353278194652641 : Int) * 71747783783120174159329 = (49282353278194652641 : Int) * 71747783783120174159329 := rfl
  have hBridge19 : (q11EdgeS002G014082F01LogP0 * (q11EdgeS002G014082F01LogY ^ 2)) = q11EdgeS002G014082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 0 q11EdgeS002G014082F01LogP0 q11EdgeS002G014082F01LogP1 q11EdgeS002G014082F01LogP0_exact hBridge19
theorem q11EdgeS002G014082F01LogP2_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F01LogP2 := by
  have hBridge1 : q11EdgeS002G014082F01LogP2 = N3.frac (2428750344636783225724553304046648274881) (5147744477789362250288696210551784431877730241) := rfl
  have hBridge2 : q11EdgeS002G014082F01LogP1 = N3.frac (49282353278194652641) (71747783783120174159329) := rfl
  have hBridge3 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt4 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge8 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge10 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge9.trans hBridge8
  have hInt11 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5147744477789362250288696210551784431877730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49282353278194652641 : Int) * (49282353278194652641 : Int) * (5147744477789362250288696210551784431877730241 : Int) = (2428750344636783225724553304046648274881 : Int) * 71747783783120174159329 * 71747783783120174159329 := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogP1 * (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (2428750344636783225724553304046648274881) (5147744477789362250288696210551784431877730241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5147744477789362250288696210551784431877730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5147744477789362250288696210551784431877730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2428750344636783225724553304046648274881 : Int) * 5147744477789362250288696210551784431877730241 = (2428750344636783225724553304046648274881 : Int) * 5147744477789362250288696210551784431877730241 := rfl
  have hBridge19 : (q11EdgeS002G014082F01LogP1 * (q11EdgeS002G014082F01LogY ^ 2)) = q11EdgeS002G014082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 1 q11EdgeS002G014082F01LogP1 q11EdgeS002G014082F01LogP2 q11EdgeS002G014082F01LogP1_exact hBridge19
theorem q11EdgeS002G014082F01LogP3_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F01LogP3 := by
  have hBridge1 : q11EdgeS002G014082F01LogP3 = N3.frac (119694532508926966192575063489400850713672651483821680610721) (369339257763182034416234543764408364297843410697390217803628815568289) := rfl
  have hBridge2 : q11EdgeS002G014082F01LogP2 = N3.frac (2428750344636783225724553304046648274881) (5147744477789362250288696210551784431877730241) := rfl
  have hBridge3 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt4 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge8 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge10 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge9.trans hBridge8
  have hInt11 : (5147744477789362250288696210551784431877730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (369339257763182034416234543764408364297843410697390217803628815568289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2428750344636783225724553304046648274881 : Int) * (49282353278194652641 : Int) * (369339257763182034416234543764408364297843410697390217803628815568289 : Int) = (119694532508926966192575063489400850713672651483821680610721 : Int) * 5147744477789362250288696210551784431877730241 * 71747783783120174159329 := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogP2 * (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (119694532508926966192575063489400850713672651483821680610721) (369339257763182034416234543764408364297843410697390217803628815568289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (369339257763182034416234543764408364297843410697390217803628815568289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (369339257763182034416234543764408364297843410697390217803628815568289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119694532508926966192575063489400850713672651483821680610721 : Int) * 369339257763182034416234543764408364297843410697390217803628815568289 = (119694532508926966192575063489400850713672651483821680610721 : Int) * 369339257763182034416234543764408364297843410697390217803628815568289 := rfl
  have hBridge19 : (q11EdgeS002G014082F01LogP2 * (q11EdgeS002G014082F01LogY ^ 2)) = q11EdgeS002G014082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 2 q11EdgeS002G014082F01LogP2 q11EdgeS002G014082F01LogP3 q11EdgeS002G014082F01LogP2_exact hBridge19
theorem q11EdgeS002G014082F01LogP4_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F01LogP4 := by
  have hBridge1 : q11EdgeS002G014082F01LogP4 = N3.frac (5898828236573293293469369849463434584123908586371734081834033575197373335564161) (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081) := rfl
  have hBridge2 : q11EdgeS002G014082F01LogP3 = N3.frac (119694532508926966192575063489400850713672651483821680610721) (369339257763182034416234543764408364297843410697390217803628815568289) := rfl
  have hBridge3 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt4 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge8 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge10 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge9.trans hBridge8
  have hInt11 : (369339257763182034416234543764408364297843410697390217803628815568289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119694532508926966192575063489400850713672651483821680610721 : Int) * (49282353278194652641 : Int) * (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 : Int) = (5898828236573293293469369849463434584123908586371734081834033575197373335564161 : Int) * 369339257763182034416234543764408364297843410697390217803628815568289 * 71747783783120174159329 := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogP3 * (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (5898828236573293293469369849463434584123908586371734081834033575197373335564161) (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5898828236573293293469369849463434584123908586371734081834033575197373335564161 : Int) * 26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 = (5898828236573293293469369849463434584123908586371734081834033575197373335564161 : Int) * 26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 := rfl
  have hBridge19 : (q11EdgeS002G014082F01LogP3 * (q11EdgeS002G014082F01LogY ^ 2)) = q11EdgeS002G014082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 3 q11EdgeS002G014082F01LogP3 q11EdgeS002G014082F01LogP4 q11EdgeS002G014082F01LogP3_exact hBridge19
theorem q11EdgeS002G014082F01LogP5_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F01LogP5 := by
  have hBridge1 : q11EdgeS002G014082F01LogP5 = N3.frac (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201) (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649) := rfl
  have hBridge2 : q11EdgeS002G014082F01LogP4 = N3.frac (5898828236573293293469369849463434584123908586371734081834033575197373335564161) (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081) := rfl
  have hBridge3 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt4 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge8 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge10 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge9.trans hBridge8
  have hInt11 : (26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5898828236573293293469369849463434584123908586371734081834033575197373335564161 : Int) * (49282353278194652641 : Int) * (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 : Int) = (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201 : Int) * 26499273208610873858174947908978389144124943278118171898602278367220802744973766117965918081 * 71747783783120174159329 := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogP4 * (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201) (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201 : Int) * 1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 = (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201 : Int) * 1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 := rfl
  have hBridge19 : (q11EdgeS002G014082F01LogP4 * (q11EdgeS002G014082F01LogY ^ 2)) = q11EdgeS002G014082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 4 q11EdgeS002G014082F01LogP4 q11EdgeS002G014082F01LogP5 q11EdgeS002G014082F01LogP4_exact hBridge19
theorem q11EdgeS002G014082F01LogP6_exact : (q11EdgeS002G014082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F01LogP6 := by
  have hBridge1 : q11EdgeS002G014082F01LogP6 = N3.frac (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841) (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521) := rfl
  have hBridge2 : q11EdgeS002G014082F01LogP5 = N3.frac (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201) (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649) := rfl
  have hBridge3 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hInt4 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge8 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge10 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge9.trans hBridge8
  have hInt11 : (1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290708137082195022723719979522940062811841303054479830731997639463369036060025064653700301163599201 : Int) * (49282353278194652641 : Int) * (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 : Int) = (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841 : Int) * 1901264124581242159239697473770463665871480699382185667381930528951569270598975464159027720162063898471857855927649 * 71747783783120174159329 := rfl
  have hBridge15 : (q11EdgeS002G014082F01LogP5 * (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841) (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841 : Int) * 136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 = (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841 : Int) * 136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 := rfl
  have hBridge19 : (q11EdgeS002G014082F01LogP5 * (q11EdgeS002G014082F01LogY ^ 2)) = q11EdgeS002G014082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01LogY ^ 2) 5 q11EdgeS002G014082F01LogP5 q11EdgeS002G014082F01LogP6 q11EdgeS002G014082F01LogP5_exact hBridge19
def q11EdgeS002G014082F01LogPositive : QI := ⟨((2990847328833 : Rat) / 1099511627776), ((2990847328835 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082F01LogPositive_exact : logPos q11EdgeS002G014082F01LogArgument q11EdgeS002G014082F01LogK = q11EdgeS002G014082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082F01LogArgument q11EdgeS002G014082F01LogK q11EdgeS002G014082F01LogDown q11EdgeS002G014082F01LogUp q11EdgeS002G014082F01LogY q11EdgeS002G014082F01LogH0 q11EdgeS002G014082F01LogP6 q11EdgeS002G014082F01LogPositive
    q11EdgeS002G014082F01LogDown_exact q11EdgeS002G014082F01LogUp_exact q11EdgeS002G014082F01LogY_exact q11EdgeS002G014082F01LogH0_exact q11EdgeS002G014082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01LogDown = N3.frac (130418814351) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G014082F01LogUp = N3.frac (1043350514809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082F01LogY = N3.frac (-7020139121) (267857767823) := rfl
  have hBridge7 : q11EdgeS002G014082F01LogH0 = N3.frac (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652) (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785) := rfl
  have hBridge8 : q11EdgeS002G014082F01LogP6 = N3.frac (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841) (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (130418814351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130418814350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (267857767823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267857767822 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7020139121 : Int) * 1 < (0 : Int) * 267857767823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7020139120 rfl
  have hBridge16 : q11EdgeS002G014082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082F01LogY) = N3.frac (7020139121) (267857767823) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7020139121) (267857767823))
  have hInt18 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7020139121 : Int) * (6589389181881113419788734427051475433600974975321391827391547723990297937308794921580014205049818170583260650198236652 : Int) * (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) = (-46258428779217788689296990106423583372192642327995712315641083561922800774147076686349984852605944293248199478196537525921262892 : Int) * 267857767823 * 6587880191674004081765551746614656602244680623359273337478389282817187522625449983311031050361551408204987470789303785 := rfl
  have hBridge22 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0) = N3.frac (-46258428779217788689296990106423583372192642327995712315641083561922800774147076686349984852605944293248199478196537525921262892) (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46258428779217788689296990106423583372192642327995712315641083561922800774147076686349984852605944293248199478196537525921262892 : Int) * (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) = (-92516857558435577378593980212847166744385284655991424631282167123845601548294153372699969705211888586496398956393075051842525784 : Int) * 1 * 1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) = N3.frac (-92516857558435577378593980212847166744385284655991424631282167123845601548294153372699969705211888586496398956393075051842525784) (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36538876500305552203930883559387717186689061283983410488136550359925147704677095633760899325214106476778191501590446358905667171799386274016150536783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7020139121 : Int) * (14326781112530574340206845116446685188071279342113766294372384872629043478923787055425157085240528811724520835540139841 : Int) * (36538876500305552203930883559387717186689061283983410488136550359925147704677095633760899325214106476778191501590446358905667171799386274016150536783 : Int) = (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * 267857767823 * 136411487325058220676527807919063744264319203984287323686485010404600230023164145636653528386385199032825405050043361269117056618022387521 := rfl
  have hBridge32 : ((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) = N3.frac (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761) (36538876500305552203930883559387717186689061283983410488136550359925147704677095633760899325214106476778191501590446358905667171799386274016150536783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (267857767823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7020139121 : Int) * (-7020139121 : Int) * (71747783783120174159329 : Int) = (49282353278194652641 : Int) * 267857767823 * 267857767823 := rfl
  have hBridge37 : (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) = N3.frac (49282353278194652641) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082F01LogY ^ 2) = (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogY) := pow_two q11EdgeS002G014082F01LogY
  have hBridge39 : (q11EdgeS002G014082F01LogY ^ 2) = N3.frac (49282353278194652641) (71747783783120174159329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 71747783783120174159329 - (49282353278194652641 : Int) * 1) * (71747783783120174159329 : Int) = (71698501429841979506688 : Int) * 1 * 71747783783120174159329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2)) = N3.frac (71698501429841979506688) (71747783783120174159329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (36538876500305552203930883559387717186689061283983410488136550359925147704677095633760899325214106476778191501590446358905667171799386274016150536783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71747783783120174159329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (36513778556855206469323401564592942425857663090744753800810837691015278520623076894085844858523290325035663419537465902376791609383621529430053093376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71698501429841979506688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * 71747783783120174159329 * (36513778556855206469323401564592942425857663090744753800810837691015278520623076894085844858523290325035663419537465902376791609383621529430053093376 : Int) = (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * 36538876500305552203930883559387717186689061283983410488136550359925147704677095633760899325214106476778191501590446358905667171799386274016150536783 * (71698501429841979506688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))) = N3.frac (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761) (36513778556855206469323401564592942425857663090744753800810837691015278520623076894085844858523290325035663419537465902376791609383621529430053093376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36513778556855206469323401564592942425857663090744753800810837691015278520623076894085844858523290325035663419537465902376791609383621529430053093376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * (18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 : Int) = (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * 1 * 36513778556855206469323401564592942425857663090744753800810837691015278520623076894085844858523290325035663419537465902376791609383621529430053093376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2)))) = N3.frac (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761) (18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G014082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G014082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1043350514809 : Int) * 137438953472 - (130418814351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G014082F01LogUp - q11EdgeS002G014082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043350514808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (130418814351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1043350514808 : Int) = (1 : Int) * 1099511627776 * (130418814351 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082F01LogUp - q11EdgeS002G014082F01LogDown) / q11EdgeS002G014082F01LogDown) = N3.frac (1) (1043350514808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-92516857558435577378593980212847166744385284655991424631282167123845601548294153372699969705211888586496398956393075051842525784 : Int) * 18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 - (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * 1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055) * (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 : Int) = (-157936191522332857011141137430447863169408643290544245177120782321506749751721887931424254689884936969252477080157831337686154334701638792045784318741 : Int) * 1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 * 18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) = N3.frac (-157936191522332857011141137430447863169408643290544245177120782321506749751721887931424254689884936969252477080157831337686154334701638792045784318741) (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (287283585638099149104993880184070372594190330980915278298081789923549697680607208610733242113892693692726348124679654783829241540350797288701952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-157936191522332857011141137430447863169408643290544245177120782321506749751721887931424254689884936969252477080157831337686154334701638792045784318741 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520) * (287283585638099149104993880184070372594190330980915278298081789923549697680607208610733242113892693692726348124679654783829241540350797288701952000000000000000000000 : Int) = (781457260676213351658269354406743861122805405555060759953334298840066530266225756477596830880985914388651024478268600180385288744800878951522656035348131860163074811 : Int) * 3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogK : Rat) * L2.lo)) = N3.frac (781457260676213351658269354406743861122805405555060759953334298840066530266225756477596830880985914388651024478268600180385288744800878951522656035348131860163074811) (287283585638099149104993880184070372594190330980915278298081789923549697680607208610733242113892693692726348124679654783829241540350797288701952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-92516857558435577378593980212847166744385284655991424631282167123845601548294153372699969705211888586496398956393075051842525784 : Int) * 18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 + (100575996566079788234284836633955175199550430646091993595774781186411750247202816485263540541667368005914952192554942863614819761 : Int) * 1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055) * (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 : Int) = (-157936191522332856977951058563641533052094647201339037361269140208296391865116210139908377108308007529115508701407599895734220111158507647052893797611 : Int) * 1764614882827156123038311467664200814412929723048555147944280720796857698789260341020625379882488257305050231141305327794345110055 * 18256889278427603234661700782296471212928831545372376900405418845507639260311538447042922429261645162517831709768732951188395804691810764715026546688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) = N3.frac (-157936191522332856977951058563641533052094647201339037361269140208296391865116210139908377108308007529115508701407599895734220111158507647052893797611) (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043350514808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (430340961562936361959882947011273964304751029283777455509556301358394353993057691966011742975453064545063176015977276706583615396306968025425625743360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157936191522332856977951058563641533052094647201339037361269140208296391865116210139908377108308007529115508701407599895734220111158507647052893797611 : Int) * 1043350514808 + (1 : Int) * 3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520) * (430340961562936361959882947011273964304751029283777455509556301358394353993057691966011742975453064545063176015977276706583615396306968025425625743360 : Int) = (-22562313074206518985324844689002629896765656865068564597185938028098225922169482489327553629855517088210359017848474878253778539002112136712386419453 : Int) * 3012386730940554533719180629078917750133257204986442188566894109508760477951403843762082200828171451815442232111840936946085307774148776177979380203520 * 1043350514808 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogUp - q11EdgeS002G014082F01LogDown) / q11EdgeS002G014082F01LogDown)) = N3.frac (-22562313074206518985324844689002629896765656865068564597185938028098225922169482489327553629855517088210359017848474878253778539002112136712386419453) (430340961562936361959882947011273964304751029283777455509556301358394353993057691966011742975453064545063176015977276706583615396306968025425625743360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (430340961562936361959882947011273964304751029283777455509556301358394353993057691966011742975453064545063176015977276706583615396306968025425625743360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41040512234014164157856268597724338942027190140130754042583112846221385382943886944390463159127527670389478303525664969118463077192971041243136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22562313074206518985324844689002629896765656865068564597185938028098225922169482489327553629855517088210359017848474878253778539002112136712386419453 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 430340961562936361959882947011273964304751029283777455509556301358394353993057691966011742975453064545063176015977276706583615396306968025425625743360) * (41040512234014164157856268597724338942027190140130754042583112846221385382943886944390463159127527670389478303525664969118463077192971041243136000000000000000000000 : Int) = (111636751525212671258246983626164711287825363392208833398623151811190754447053943023500335782886352462588305598555714062617823993121794047458670839076432122349541267 : Int) * 430340961562936361959882947011273964304751029283777455509556301358394353993057691966011742975453064545063176015977276706583615396306968025425625743360 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogUp - q11EdgeS002G014082F01LogDown) / q11EdgeS002G014082F01LogDown)) + ((q11EdgeS002G014082F01LogK : Rat) * L2.hi)) = N3.frac (111636751525212671258246983626164711287825363392208833398623151811190754447053943023500335782886352462588305598555714062617823993121794047458670839076432122349541267) (41040512234014164157856268597724338942027190140130754042583112846221385382943886944390463159127527670389478303525664969118463077192971041243136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (287283585638099149104993880184070372594190330980915278298081789923549697680607208610733242113892693692726348124679654783829241540350797288701952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990847328833 : Int) * 287283585638099149104993880184070372594190330980915278298081789923549697680607208610733242113892693692726348124679654783829241540350797288701952000000000000000000000 ≤ (781457260676213351658269354406743861122805405555060759953334298840066530266225756477596830880985914388651024478268600180385288744800878951522656035348131860163074811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202054829367317545476657304401854388870064171577452975725110791585486681683553528757981566707802654974125368448098950485241816288119862095593040408589194251873550336 rfl
  have hInt115 : (781457260676213351658269354406743861122805405555060759953334298840066530266225756477596830880985914388651024478268600180385288744800878951522656035348131860163074811 : Int) * 1099511627776 < ((2990847328833 : Int)+1) * 287283585638099149104993880184070372594190330980915278298081789923549697680607208610733242113892693692726348124679654783829241540350797288701952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85228756270781603628336575782215983724126159403462302572970998338063015997053679852751675406090038718600979676580704298587425252230935193108911591410805748126449663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogK : Rat) * L2.lo))) = N3.frac (2990847328833) 1099511627776 := root129_rdn_cert (2990847328833 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41040512234014164157856268597724338942027190140130754042583112846221385382943886944390463159127527670389478303525664969118463077192971041243136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990847328835 : Int)-1) * 41040512234014164157856268597724338942027190140130754042583112846221385382943886944390463159127527670389478303525664969118463077192971041243136000000000000000000000 < (111636751525212671258246983626164711287825363392208833398623151811190754447053943023500335782886352462588305598555714062617823993121794047458670839076432122349541267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31074090890706979840106756135479342977567650492185779563887552137175250508510178143301500812940050291194206163375256334358615480361618020928207322918508126055432191 rfl
  have hInt119 : (111636751525212671258246983626164711287825363392208833398623151811190754447053943023500335782886352462588305598555714062617823993121794047458670839076432122349541267 : Int) * 1099511627776 ≤ (2990847328835 : Int) * 41040512234014164157856268597724338942027190140130754042583112846221385382943886944390463159127527670389478303525664969118463077192971041243136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9966421343307184317749512462244995964459539647944974478695560709046134874433708801088962346187477379195272140150408634759847596831353020314928677081491873944567808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogUp - q11EdgeS002G014082F01LogDown) / q11EdgeS002G014082F01LogDown)) + ((q11EdgeS002G014082F01LogK : Rat) * L2.hi))) = N3.frac (2990847328835) 1099511627776 := root129_rup_cert (2990847328835 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082F01LogPositive.lo = N3.frac (2990847328833) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082F01LogPositive.hi = N3.frac (2990847328835) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990847328833 : Int) * 1099511627776 = (2990847328833 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogK : Rat) * L2.lo))) = q11EdgeS002G014082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990847328835 : Int) * 1099511627776 = (2990847328835 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082F01LogY * q11EdgeS002G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082F01LogY) * q11EdgeS002G014082F01LogP6) / ((1 : Rat) - (q11EdgeS002G014082F01LogY ^ 2))))) + ((q11EdgeS002G014082F01LogUp - q11EdgeS002G014082F01LogDown) / q11EdgeS002G014082F01LogDown)) + ((q11EdgeS002G014082F01LogK : Rat) * L2.hi))) = q11EdgeS002G014082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082F01LogValue : QI := ⟨((2990847328833 : Rat) / 1099511627776), ((2990847328835 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082F01LogValue_exact : logI q11EdgeS002G014082F01LogArgument = q11EdgeS002G014082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082F01LogArgument q11EdgeS002G014082F01LogK q11EdgeS002G014082F01LogPositive q11EdgeS002G014082F01LogValue q11EdgeS002G014082F01LogK_exact q11EdgeS002G014082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01LogArgument = N3.frac (93647789201539667092250948868690291008441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (93647789201539667092250948868690291008441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93647789201539667092250948868690291008440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F01LogPositive.lo = N3.frac (2990847328833) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082F01LogPositive.hi = N3.frac (2990847328835) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082F01LogValue.lo = N3.frac (2990847328833) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082F01LogValue.hi = N3.frac (2990847328835) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2990847328833 : Int) * 1099511627776 = (2990847328833 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082F01LogPositive.lo = q11EdgeS002G014082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2990847328835 : Int) * 1099511627776 = (2990847328835 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082F01LogPositive.hi = q11EdgeS002G014082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082F01AtanMagnitude : Rat := ((305743437306517024021 : Rat) / 12989986356250000000)
def q11EdgeS002G014082F01AtanReduced : Rat := ((12989986356250000000 : Rat) / 305743437306517024021)
def q11EdgeS002G014082F01AtanRatio : Rat := ((12989986356250000000 : Rat) / 305743437306517024021)
def q11EdgeS002G014082F01AtanDown : Rat := ((46714464811 : Rat) / 1099511627776)
def q11EdgeS002G014082F01AtanUp : Rat := ((11678616203 : Rat) / 274877906944)
def q11EdgeS002G014082F01AtanIndex : Nat := 0
theorem q11EdgeS002G014082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082F01AtanArgument = q11EdgeS002G014082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082F01AtanArgument = N3.frac (305743437306517024021) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (305743437306517024021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305743437306517024021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082F01AtanMagnitude = N3.frac (305743437306517024021) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305743437306517024021 : Int) * 12989986356250000000 = (305743437306517024021 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082F01AtanArgument = q11EdgeS002G014082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082F01AtanMagnitude = q11EdgeS002G014082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G014082F01AtanMagnitude = N3.frac (305743437306517024021) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (305743437306517024021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292753450950267024020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (305743437306517024021 : Int) = (12989986356250000000 : Int) * 1 * (305743437306517024021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082F01AtanMagnitude) = N3.frac (12989986356250000000) (305743437306517024021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082F01AtanReduced = N3.frac (12989986356250000000) (305743437306517024021) := rfl
  have hInt14 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 305743437306517024021 = (12989986356250000000 : Int) * 305743437306517024021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082F01AtanMagnitude) = q11EdgeS002G014082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082F01AtanIndex_exact : atIdx q11EdgeS002G014082F01AtanReduced = q11EdgeS002G014082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G014082F01AtanReduced = N3.frac (12989986356250000000) (305743437306517024021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305743437306517024021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305743437306517024020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 305743437306517024021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201823546456517024020 rfl
  have hBridge13 : q11EdgeS002G014082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082F01AtanIndex]
theorem q11EdgeS002G014082F01AtanRatio_exact : (q11EdgeS002G014082F01AtanReduced - (q11EdgeS002G014082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082F01AtanReduced * ((q11EdgeS002G014082F01AtanIndex : Rat) / 4)) = q11EdgeS002G014082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G014082F01AtanReduced = N3.frac (12989986356250000000) (305743437306517024021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 305743437306517024021) * (305743437306517024021 : Int) = (12989986356250000000 : Int) * 305743437306517024021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082F01AtanReduced - ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (305743437306517024021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305743437306517024021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082F01AtanReduced * ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082F01AtanReduced * ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (305743437306517024021 : Int) = (12989986356250000000 : Int) * 305743437306517024021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F01AtanReduced - ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F01AtanReduced * ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (305743437306517024021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082F01AtanRatio = N3.frac (12989986356250000000) (305743437306517024021) := rfl
  have hInt35 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305743437306517024021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 305743437306517024021 = (12989986356250000000 : Int) * 305743437306517024021 := rfl
  have hBridge38 : ((q11EdgeS002G014082F01AtanReduced - ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F01AtanReduced * ((q11EdgeS002G014082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082F01AtanDown_exact : rdn q11EdgeS002G014082F01AtanRatio = q11EdgeS002G014082F01AtanDown := by
  have hBridge1 : q11EdgeS002G014082F01AtanRatio = N3.frac (12989986356250000000) (305743437306517024021) := rfl
  have hInt2 : 0 < (305743437306517024021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46714464811 : Int) * 305743437306517024021 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98994391598553774969 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((46714464811 : Int)+1) * 305743437306517024021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206749045707963249051 rfl
  have hBridge5 : (rdn q11EdgeS002G014082F01AtanRatio) = N3.frac (46714464811) 1099511627776 := root129_rdn_cert (46714464811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46714464811 : Int) * 1099511627776 = (46714464811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082F01AtanRatio) = q11EdgeS002G014082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082F01AtanUp_exact : rup q11EdgeS002G014082F01AtanRatio = q11EdgeS002G014082F01AtanUp := by
  have hBridge1 : q11EdgeS002G014082F01AtanRatio = N3.frac (12989986356250000000) (305743437306517024021) := rfl
  have hInt2 : 0 < (305743437306517024021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46714464812 : Int)-1) * 305743437306517024021 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98994391598553774968 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (46714464812 : Int) * 305743437306517024021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206749045707963249052 rfl
  have hBridge5 : (rup q11EdgeS002G014082F01AtanRatio) = N3.frac (46714464812) 1099511627776 := root129_rup_cert (46714464812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F01AtanUp = N3.frac (11678616203) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46714464812 : Int) * 274877906944 = (11678616203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082F01AtanRatio) = q11EdgeS002G014082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082F01AtanH0 : Rat := ((1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G014082F01AtanH1 : Rat := ((352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G014082F01AtanH2 : Rat := ((174692643042020533488100895591355190207766365122971971143248517248281801099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G014082F01AtanH3 : Rat := ((144485823195482496677735187568886534521077077641615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G014082F01AtanH4 : Rat := ((13278543844757717506376447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F01AtanP1 : Rat := ((2182241222578157265721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082F01AtanP2 : Rat := ((4762176753519410520444613326029983001649841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082F01AtanP3 : Rat := ((10392218420733478305549599918113133723960191528243682304434400361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082F01AtanP4 : Rat := ((22678327431760672420719724899336533740826073935332199503629537569150266368127975325281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082F01AtanP5 : Rat := ((49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082F01AtanP6 : Rat := ((107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082F01AtanH6_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 6 0 = q11EdgeS002G014082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082F01AtanH5_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 5 1 = q11EdgeS002G014082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2182241222578157265721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH6)) = q11EdgeS002G014082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F01AtanDown ^ 2) 5 0 q11EdgeS002G014082F01AtanH6 q11EdgeS002G014082F01AtanH5 q11EdgeS002G014082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d55b4fbef5e4152 : q11EdgeS002G014082F01AtanH4 = N3.frac (13278543844757717506376447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanH4_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 4 2 = q11EdgeS002G014082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH4 = N3.frac (13278543844757717506376447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d55b4fbef5e4152
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2182241222578157265721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2182241222578157265721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH5) = N3.frac (-2182241222578157265721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2182241222578157265721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278543844757717506376447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH5)) = N3.frac (13278543844757717506376447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278543844757717506376447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278543844757717506376447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH5)) = q11EdgeS002G014082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F01AtanDown ^ 2) 4 1 q11EdgeS002G014082F01AtanH5 q11EdgeS002G014082F01AtanH4 q11EdgeS002G014082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eec5118b79717dc0 : q11EdgeS002G014082F01AtanH3 = N3.frac (144485823195482496677735187568886534521077077641615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanH3_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 3 3 = q11EdgeS002G014082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH3 = N3.frac (144485823195482496677735187568886534521077077641615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eec5118b79717dc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F01AtanH4 = N3.frac (13278543844757717506376447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d55b4fbef5e4152
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2182241222578157265721 : Int) * (13278543844757717506376447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28976985753841746347087267146497774980034873287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH4) = N3.frac (-28976985753841746347087267146497774980034873287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28976985753841746347087267146497774980034873287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144485823195482496677735187568886534521077077641615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH4)) = N3.frac (144485823195482496677735187568886534521077077641615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144485823195482496677735187568886534521077077641615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144485823195482496677735187568886534521077077641615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH4)) = q11EdgeS002G014082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F01AtanDown ^ 2) 3 2 q11EdgeS002G014082F01AtanH4 q11EdgeS002G014082F01AtanH3 q11EdgeS002G014082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb178567e2fa8bfc : q11EdgeS002G014082F01AtanH2 = N3.frac (174692643042020533488100895591355190207766365122971971143248517248281801099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanH2_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 2 4 = q11EdgeS002G014082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH2 = N3.frac (174692643042020533488100895591355190207766365122971971143248517248281801099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb178567e2fa8bfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F01AtanH3 = N3.frac (144485823195482496677735187568886534521077077641615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eec5118b79717dc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2182241222578157265721 : Int) * (144485823195482496677735187568886534521077077641615 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-45043274207903028129111396438748571830908133542861142158099335937511345 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH3) = N3.frac (-45043274207903028129111396438748571830908133542861142158099335937511345) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-45043274207903028129111396438748571830908133542861142158099335937511345 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174692643042020533488100895591355190207766365122971971143248517248281801099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH3)) = N3.frac (174692643042020533488100895591355190207766365122971971143248517248281801099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174692643042020533488100895591355190207766365122971971143248517248281801099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174692643042020533488100895591355190207766365122971971143248517248281801099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH3)) = q11EdgeS002G014082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F01AtanDown ^ 2) 2 3 q11EdgeS002G014082F01AtanH3 q11EdgeS002G014082F01AtanH2 q11EdgeS002G014082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0cde5ce3cb80aa90 : q11EdgeS002G014082F01AtanH1 = N3.frac (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanH1_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 1 5 = q11EdgeS002G014082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH1 = N3.frac (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cde5ce3cb80aa90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F01AtanH2 = N3.frac (174692643042020533488100895591355190207766365122971971143248517248281801099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb178567e2fa8bfc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2182241222578157265721 : Int) * (174692643042020533488100895591355190207766365122971971143248517248281801099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-381221486927428507190914488203191491399107726651896610137679794091080832172496815986683012827379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH2) = N3.frac (-381221486927428507190914488203191491399107726651896610137679794091080832172496815986683012827379) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-381221486927428507190914488203191491399107726651896610137679794091080832172496815986683012827379 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH2)) = N3.frac (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH2)) = q11EdgeS002G014082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F01AtanDown ^ 2) 1 4 q11EdgeS002G014082F01AtanH2 q11EdgeS002G014082F01AtanH1 q11EdgeS002G014082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_62ce11b31873bc74 : q11EdgeS002G014082F01AtanH0 = N3.frac (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanH0_exact : hsum (-q11EdgeS002G014082F01AtanDown ^ 2) 0 6 = q11EdgeS002G014082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge8 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (-2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F01AtanH0 = N3.frac (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62ce11b31873bc74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F01AtanH1 = N3.frac (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cde5ce3cb80aa90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2182241222578157265721 : Int) * (352056639440022735087987667029772907418047138462195810431124185496575173921633193937802061331707661 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-768272511268352713163759997112527615788555337943727997621288211876361293636500460539053634452416426207459387283468388581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH1) = N3.frac (-768272511268352713163759997112527615788555337943727997621288211876361293636500460539053634452416426207459387283468388581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-768272511268352713163759997112527615788555337943727997621288211876361293636500460539053634452416426207459387283468388581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH1)) = N3.frac (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F01AtanDown ^ 2)) * q11EdgeS002G014082F01AtanH1)) = q11EdgeS002G014082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F01AtanDown ^ 2) 0 5 q11EdgeS002G014082F01AtanH1 q11EdgeS002G014082F01AtanH0 q11EdgeS002G014082F01AtanH1_exact hBridge33
theorem q11EdgeS002G014082F01AtanP0_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8cea9978794c3981 : q11EdgeS002G014082F01AtanP1 = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanP1_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP1 = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cea9978794c3981
  have hBridge2 : q11EdgeS002G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge10 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2182241222578157265721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01AtanP0 * (q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2182241222578157265721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2182241222578157265721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F01AtanP0 * (q11EdgeS002G014082F01AtanDown ^ 2)) = q11EdgeS002G014082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01AtanDown ^ 2) 0 q11EdgeS002G014082F01AtanP0 q11EdgeS002G014082F01AtanP1 q11EdgeS002G014082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79686ed7d5e6bf3a : q11EdgeS002G014082F01AtanP2 = N3.frac (4762176753519410520444613326029983001649841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanP2_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP2 = N3.frac (4762176753519410520444613326029983001649841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79686ed7d5e6bf3a
  have hBridge2 : q11EdgeS002G014082F01AtanP1 = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cea9978794c3981
  have hBridge3 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge10 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2182241222578157265721 : Int) * (2182241222578157265721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4762176753519410520444613326029983001649841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01AtanP1 * (q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (4762176753519410520444613326029983001649841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4762176753519410520444613326029983001649841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4762176753519410520444613326029983001649841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F01AtanP1 * (q11EdgeS002G014082F01AtanDown ^ 2)) = q11EdgeS002G014082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01AtanDown ^ 2) 1 q11EdgeS002G014082F01AtanP1 q11EdgeS002G014082F01AtanP2 q11EdgeS002G014082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60157b04bf30691f : q11EdgeS002G014082F01AtanP3 = N3.frac (10392218420733478305549599918113133723960191528243682304434400361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanP3_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP3 = N3.frac (10392218420733478305549599918113133723960191528243682304434400361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60157b04bf30691f
  have hBridge2 : q11EdgeS002G014082F01AtanP2 = N3.frac (4762176753519410520444613326029983001649841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79686ed7d5e6bf3a
  have hBridge3 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge10 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4762176753519410520444613326029983001649841 : Int) * (2182241222578157265721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10392218420733478305549599918113133723960191528243682304434400361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01AtanP2 * (q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (10392218420733478305549599918113133723960191528243682304434400361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10392218420733478305549599918113133723960191528243682304434400361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10392218420733478305549599918113133723960191528243682304434400361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F01AtanP2 * (q11EdgeS002G014082F01AtanDown ^ 2)) = q11EdgeS002G014082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01AtanDown ^ 2) 2 q11EdgeS002G014082F01AtanP2 q11EdgeS002G014082F01AtanP3 q11EdgeS002G014082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0cbc6966d3c8228 : q11EdgeS002G014082F01AtanP4 = N3.frac (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanP4_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP4 = N3.frac (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0cbc6966d3c8228
  have hBridge2 : q11EdgeS002G014082F01AtanP3 = N3.frac (10392218420733478305549599918113133723960191528243682304434400361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60157b04bf30691f
  have hBridge3 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge10 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10392218420733478305549599918113133723960191528243682304434400361 : Int) * (2182241222578157265721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01AtanP3 * (q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F01AtanP3 * (q11EdgeS002G014082F01AtanDown ^ 2)) = q11EdgeS002G014082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01AtanDown ^ 2) 3 q11EdgeS002G014082F01AtanP3 q11EdgeS002G014082F01AtanP4 q11EdgeS002G014082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ebced7b764fa4fc6 : q11EdgeS002G014082F01AtanP5 = N3.frac (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanP5_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP5 = N3.frac (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebced7b764fa4fc6
  have hBridge2 : q11EdgeS002G014082F01AtanP4 = N3.frac (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0cbc6966d3c8228
  have hBridge3 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge10 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22678327431760672420719724899336533740826073935332199503629537569150266368127975325281 : Int) * (2182241222578157265721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01AtanP4 * (q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F01AtanP4 * (q11EdgeS002G014082F01AtanDown ^ 2)) = q11EdgeS002G014082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01AtanDown ^ 2) 4 q11EdgeS002G014082F01AtanP4 q11EdgeS002G014082F01AtanP5 q11EdgeS002G014082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_416d6ca419ba4504 : q11EdgeS002G014082F01AtanP6 = N3.frac (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanP6_exact : (q11EdgeS002G014082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G014082F01AtanP6 = N3.frac (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_416d6ca419ba4504
  have hBridge2 : q11EdgeS002G014082F01AtanP5 = N3.frac (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebced7b764fa4fc6
  have hBridge3 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46714464811 : Int) * (46714464811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2182241222578157265721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F01AtanDown ^ 2) = (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanDown) := pow_two q11EdgeS002G014082F01AtanDown
  have hBridge10 : (q11EdgeS002G014082F01AtanDown ^ 2) = N3.frac (2182241222578157265721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49489580980713171174005409163455674674516255188699550595023366139024713637120657691002752368854218525992601 : Int) * (2182241222578157265721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F01AtanP5 * (q11EdgeS002G014082F01AtanDown ^ 2)) = N3.frac (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F01AtanP5 * (q11EdgeS002G014082F01AtanDown ^ 2)) = q11EdgeS002G014082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F01AtanDown ^ 2) 5 q11EdgeS002G014082F01AtanP5 q11EdgeS002G014082F01AtanP6 q11EdgeS002G014082F01AtanP5_exact hBridge19
def q11EdgeS002G014082F01AtanSeries : QI := ⟨((937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Rat) / (6435 * 2 ^ 520)), ((937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G014082F01AtanShifted : QI := ⟨((937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Rat) / (6435 * 2 ^ 520)), ((937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G014082F01AtanPositive : QI := ⟨((643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151 : Rat) / (122737884521484375 * 2 ^ 520)), ((643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G014082F01AtanValue : QI := ⟨((1680422439175 : Rat) / 1099511627776), ((1680422439177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9069f636704008d7 : q11EdgeS002G014082F01AtanSeries.lo = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_564f38679a86b2de : q11EdgeS002G014082F01AtanSeries.hi = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanSeries_exact : atser q11EdgeS002G014082F01AtanRatio = q11EdgeS002G014082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082F01AtanRatio q11EdgeS002G014082F01AtanDown q11EdgeS002G014082F01AtanUp q11EdgeS002G014082F01AtanH0 q11EdgeS002G014082F01AtanP6 q11EdgeS002G014082F01AtanSeries
    q11EdgeS002G014082F01AtanDown_exact q11EdgeS002G014082F01AtanUp_exact q11EdgeS002G014082F01AtanH0_exact q11EdgeS002G014082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01AtanDown = N3.frac (46714464811) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082F01AtanUp = N3.frac (11678616203) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G014082F01AtanH0 = N3.frac (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62ce11b31873bc74
  have hBridge7 : q11EdgeS002G014082F01AtanP6 = N3.frac (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_416d6ca419ba4504
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46714464811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46714464811 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (46714464811 : Int) * (1277445417141751399166516230144378350177415812112521910853555093275744211604699890881135396239215810134564610739226540832539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (59675178987041561935274237162539939888833126561845392377034878379079575692844690894782339251343388700765975683183510939078897759285129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanH0) = N3.frac (59675178987041561935274237162539939888833126561845392377034878379079575692844690894782339251343388700765975683183510939078897759285129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46714464811 : Int) * (107998203704232229915743871410003512118158175807251172619601428711578920932714233791140245192767185188279142993842527161636930321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) = N3.frac (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) / (13 : Rat)) = N3.frac (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((59675178987041561935274237162539939888833126561845392377034878379079575692844690894782339251343388700765975683183510939078897759285129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanH0) - ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) / (13 : Rat))) = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((59675178987041561935274237162539939888833126561845392377034878379079575692844690894782339251343388700765975683183510939078897759285129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5045078286592566356171078575871518020230112177879786421976857630392378570160630373155048107623434584193386435031093924767600090638413434331 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (937857240678265919088874954290436777253473736415726649629342241217845953286324981894973572962075896945776024993949473124851336489184746890908549699601606330997 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanH0) + ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) / (13 : Rat))) = N3.frac (937857240678265919088874954290436777253473736415726649629342241217845953286324981894973572962075896945776024993949473124851336489184746890908549699601606330997) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11678616203 : Int) * 1099511627776 - (46714464811 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082F01AtanUp - q11EdgeS002G014082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((937857240678265919088874954290436777253473736415726649629342241217845953286324981894973572962075896945776024993949473124851336489184746890908549699601606330997 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanH0) + ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F01AtanUp - q11EdgeS002G014082F01AtanDown)) = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082F01AtanSeries.lo = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9069f636704008d7
  have hBridge52 : q11EdgeS002G014082F01AtanSeries.hi = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_564f38679a86b2de
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanH0) - ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) / (13 : Rat))) = q11EdgeS002G014082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanH0) + ((q11EdgeS002G014082F01AtanDown * q11EdgeS002G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F01AtanUp - q11EdgeS002G014082F01AtanDown)) = q11EdgeS002G014082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_81d3345f4da3f5b2 : q11EdgeS002G014082F01AtanShifted.lo = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c53e4ff5852dd4fb : q11EdgeS002G014082F01AtanShifted.hi = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanShifted_exact : atanS q11EdgeS002G014082F01AtanReduced = q11EdgeS002G014082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082F01AtanReduced q11EdgeS002G014082F01AtanRatio q11EdgeS002G014082F01AtanIndex q11EdgeS002G014082F01AtanSeries q11EdgeS002G014082F01AtanShifted
    q11EdgeS002G014082F01AtanIndex_exact q11EdgeS002G014082F01AtanRatio_exact q11EdgeS002G014082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01AtanSeries.lo = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9069f636704008d7
  have hBridge5 : q11EdgeS002G014082F01AtanSeries.hi = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_564f38679a86b2de
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082F01AtanSeries.lo) = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082F01AtanSeries.hi) = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082F01AtanShifted.lo = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81d3345f4da3f5b2
  have hBridge17 : q11EdgeS002G014082F01AtanShifted.hi = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c53e4ff5852dd4fb
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082F01AtanSeries.lo) = q11EdgeS002G014082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082F01AtanSeries.hi) = q11EdgeS002G014082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_96b6b462c8a189c0 : q11EdgeS002G014082F01AtanPositive.lo = N3.frac (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_375e914acb8e6e96 : q11EdgeS002G014082F01AtanPositive.hi = N3.frac (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F01AtanPositive_exact : atanP q11EdgeS002G014082F01AtanMagnitude = q11EdgeS002G014082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082F01AtanMagnitude q11EdgeS002G014082F01AtanReduced q11EdgeS002G014082F01AtanShifted q11EdgeS002G014082F01AtanPositive
    q11EdgeS002G014082F01AtanReduced_exact q11EdgeS002G014082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01AtanMagnitude = N3.frac (305743437306517024021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (305743437306517024021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292753450950267024020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082F01AtanShifted.lo = N3.frac (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81d3345f4da3f5b2
  have hBridge24 : q11EdgeS002G014082F01AtanShifted.hi = N3.frac (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c53e4ff5852dd4fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (937857240698354371010158364299377355427192761593218878677391330573624628321514249034278764727550066718989595828362959426617588107516954614404769815547583613557 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F01AtanShifted.hi) = N3.frac (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (937857240678265914094247450563796084644105946302923809601531185116857395529235927806518788503051827522278398446749234773398765808401761370984459967572306343307 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F01AtanShifted.lo) = N3.frac (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082F01AtanPositive.lo = N3.frac (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96b6b462c8a189c0
  have hBridge46 : q11EdgeS002G014082F01AtanPositive.hi = N3.frac (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_375e914acb8e6e96
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F01AtanShifted.hi) = q11EdgeS002G014082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F01AtanShifted.lo) = q11EdgeS002G014082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082F01AtanValue_exact : atanI q11EdgeS002G014082F01AtanArgument = q11EdgeS002G014082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082F01AtanArgument q11EdgeS002G014082F01AtanMagnitude q11EdgeS002G014082F01AtanPositive q11EdgeS002G014082F01AtanValue
    q11EdgeS002G014082F01AtanMagnitude_exact q11EdgeS002G014082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01AtanArgument = N3.frac (305743437306517024021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (305743437306517024021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305743437306517024021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F01AtanPositive.lo = N3.frac (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96b6b462c8a189c0
  have hBridge10 : q11EdgeS002G014082F01AtanPositive.hi = N3.frac (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_375e914acb8e6e96
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1680422439175 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131758324639528964835885252050511585680280407116693094720711296713171151581084508800705009713352583811454201561415887571241279596754873976408194464842834788587535535676850176 rfl
  have hInt13 : (643865306412106812862293371389198954543364443348100678778772771278695487028975289093064620287924413211528258253306545113854222928582386928109193691127363889986009412303781151 : Int) * 1099511627776 < ((1680422439175 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289527046596704493834812261931200425210001424209049343685788302360801268016197106412771851168991281213864914685801093567644981320700576109555187035909856411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G014082F01AtanPositive.lo) = N3.frac (1680422439175) 1099511627776 := root129_rdn_cert (1680422439175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1680422439177 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131758431700500373220042567792585607143470883762853290465541538207388359958769776708499417749863674104877957414449787448831832896980935638823765222585007203696921888300204031 rfl
  have hInt17 : (643865306412489969772738553161296207476348950801933629036239701398168422868931796816441989256647863508602249563440572114403845973714559351416469650712948888642945765608325857 : Int) * 1099511627776 ≤ (1680422439177 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289526939535733085450654946189126403746810947562889147940958060866584059638511838504977443132480190920441158832767193690054428020474514447139616278167683996303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G014082F01AtanPositive.hi) = N3.frac (1680422439177) 1099511627776 := root129_rup_cert (1680422439177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082F01AtanValue.lo = N3.frac (1680422439175) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082F01AtanValue.hi = N3.frac (1680422439177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680422439175 : Int) * 1099511627776 = (1680422439175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082F01AtanPositive.lo) = q11EdgeS002G014082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680422439177 : Int) * 1099511627776 = (1680422439177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082F01AtanPositive.hi) = q11EdgeS002G014082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082F01 : EV := ⟨⟨((1819224244697 : Rat) / 1099511627776), ((1819224244703 : Rat) / 1099511627776)⟩, ⟨((2990847328833 : Rat) / 2199023255552), ((2990847328835 : Rat) / 2199023255552)⟩, ⟨((1680422439175 : Rat) / 1099511627776), ((1680422439177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082F01AtU_exact : edge q11EdgeS002G014082F01U q11EdgeS002G014082Y = q11EdgeS002G014082F01 := by
  refine q11Edge082_exact q11EdgeS002G014082F01U q11EdgeS002G014082Y q11EdgeS002G014082F01LogArgument q11EdgeS002G014082F01AtanArgument q11EdgeS002G014082F01LogValue q11EdgeS002G014082F01AtanValue q11EdgeS002G014082F01
    q11EdgeS002G014082F01LogArgument_exact q11EdgeS002G014082F01AtanArgument_exact q11EdgeS002G014082F01LogValue_exact q11EdgeS002G014082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F01U = N3.frac (305743437306517024021) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (305743437306517024021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305743437306517024021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082F01LogValue.lo = N3.frac (2990847328833) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082F01LogValue.hi = N3.frac (2990847328835) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2990847328833 : Int) * (2199023255552 : Int) = (2990847328833 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) = N3.frac (2990847328833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2990847328835 : Int) * (2199023255552 : Int) = (2990847328835 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) = N3.frac (2990847328835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082F01AtanValue.lo = N3.frac (1680422439175) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082F01AtanValue.hi = N3.frac (1680422439177) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2990847328833 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (791824073281 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) - (1 : Rat)) = N3.frac (791824073281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305743437306517024021 : Int) * (791824073281 : Int) * (172704395696615703266239447040000 : Int) = (242095013906980365287278341282901 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) - (1 : Rat))) = N3.frac (242095013906980365287278341282901) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1680422439175 : Int) * (1079402473103848145413996544 : Int) = (272858306970244943826171875 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.lo) = N3.frac (272858306970244943826171875) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((242095013906980365287278341282901 : Int) * 1079402473103848145413996544 + (272858306970244943826171875 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (285752343022219556299465841282901 : Int) * 172704395696615703266239447040000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.lo)) = N3.frac (285752343022219556299465841282901) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2990847328835 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (791824073283 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) - (1 : Rat)) = N3.frac (791824073283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305743437306517024021 : Int) * (791824073283 : Int) * (172704395696615703266239447040000 : Int) = (242095013907591852161891375330943 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) - (1 : Rat))) = N3.frac (242095013907591852161891375330943) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1680422439177 : Int) * (1079402473103848145413996544 : Int) = (272858306970569693485078125 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.hi) = N3.frac (272858306970569693485078125) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((242095013907591852161891375330943 : Int) * 1079402473103848145413996544 + (272858306970569693485078125 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (285752343022883003119503875330943 : Int) * 172704395696615703266239447040000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.hi)) = N3.frac (285752343022883003119503875330943) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1819224244697 : Int) * 172704395696615703266239447040000 ≤ (285752343022219556299465841282901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139019749692228127380806278578176 rfl
  have hInt80 : (285752343022219556299465841282901 : Int) * 1099511627776 < ((1819224244697 : Int)+1) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33684646004387575885433168461823 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.lo))) = N3.frac (1819224244697) 1099511627776 := root129_rdn_cert (1819224244697 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1819224244703 : Int)-1) * 172704395696615703266239447040000 < (285752343022883003119503875330943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4965264251979361443179048992767 rfl
  have hInt84 : (285752343022883003119503875330943 : Int) * 1099511627776 ≤ (1819224244703 : Int) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167739131444636341823060398047232 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.hi))) = N3.frac (1819224244703) 1099511627776 := root129_rup_cert (1819224244703 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082F01.g.lo = N3.frac (1819224244697) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1819224244697 : Int) * 1099511627776 = (1819224244697 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.lo))) = q11EdgeS002G014082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082F01.g.hi = N3.frac (1819224244703) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1819224244703 : Int) * 1099511627776 = (1819224244703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F01AtanValue.hi))) = q11EdgeS002G014082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082F01.l.lo = N3.frac (2990847328833) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2990847328833 : Int) * 2199023255552 = (2990847328833 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.lo) = q11EdgeS002G014082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082F01.l.hi = N3.frac (2990847328835) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2990847328835 : Int) * 2199023255552 = (2990847328835 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F01LogValue.hi) = q11EdgeS002G014082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082F01.a.lo = N3.frac (1680422439175) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680422439175 : Int) * 1099511627776 = (1680422439175 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082F01AtanValue.lo = q11EdgeS002G014082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082F01.a.hi = N3.frac (1680422439177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680422439177 : Int) * 1099511627776 = (1680422439177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082F01AtanValue.hi = q11EdgeS002G014082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082F01_exact : edge (q11EdgeS002G014082X + frequencyEdge 1) q11EdgeS002G014082Y = q11EdgeS002G014082F01 := by
  rw [q11EdgeS002G014082F01U_exact]
  exact q11EdgeS002G014082F01AtU_exact

end Li2Lean.P0.Q11Data
end
