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
def q11EdgeS002G014082F00U : Rat := ((227206570877033379021 : Rat) / 78536866429483645000)
def q11EdgeS002G014082F00LogArgument : Rat := ((51791565595235953566844346356993042918441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082F00AtanArgument : Rat := ((227206570877033379021 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082F00U_exact : q11EdgeS002G014082X + frequencyEdge 0 = q11EdgeS002G014082F00U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 2 + (1 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (227206570877033379021 : Int) * 78536866429483645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G014082X + frequencyEdge 0) = N3.frac (227206570877033379021) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082F00U = N3.frac (227206570877033379021) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227206570877033379021 : Int) * 78536866429483645000 = (227206570877033379021 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X + frequencyEdge 0) = q11EdgeS002G014082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082F00LogArgument_exact : q11EdgeS002G014082F00U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082F00LogArgument := by
  have hBridge1 : q11EdgeS002G014082F00U = N3.frac (227206570877033379021) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227206570877033379021 : Int) * (227206570877033379021 : Int) * (6168039388562555137569341322486025000000 : Int) = (51622825849700392414930283856993042918441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082F00U * q11EdgeS002G014082F00U) = N3.frac (51622825849700392414930283856993042918441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00U ^ 2) = (q11EdgeS002G014082F00U * q11EdgeS002G014082F00U) := pow_two q11EdgeS002G014082F00U
  have hBridge8 : (q11EdgeS002G014082F00U ^ 2) = N3.frac (51622825849700392414930283856993042918441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51622825849700392414930283856993042918441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (51791565595235953566844346356993042918441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082F00U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (51791565595235953566844346356993042918441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082F00LogArgument = N3.frac (51791565595235953566844346356993042918441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51791565595235953566844346356993042918441 : Int) * 6168039388562555137569341322486025000000 = (51791565595235953566844346356993042918441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082F00U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082F00AtanArgument_exact : q11EdgeS002G014082F00U / q11EdgeS002G014082Y = q11EdgeS002G014082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G014082F00U = N3.frac (227206570877033379021) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227206570877033379021 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (227206570877033379021 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082F00U / q11EdgeS002G014082Y) = N3.frac (227206570877033379021) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082F00AtanArgument = N3.frac (227206570877033379021) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227206570877033379021 : Int) * 12989986356250000000 = (227206570877033379021 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082F00U / q11EdgeS002G014082Y) = q11EdgeS002G014082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082F00LogK : Int := 3
def q11EdgeS002G014082F00LogDown : Rat := ((288510583577 : Rat) / 274877906944)
def q11EdgeS002G014082F00LogUp : Rat := ((1154042334309 : Rat) / 1099511627776)
def q11EdgeS002G014082F00LogY : Rat := ((13632676633 : Rat) / 563388490521)
theorem q11EdgeS002G014082F00LogK_exact : logRed q11EdgeS002G014082F00LogArgument = q11EdgeS002G014082F00LogK := by
  have hBridge1 : q11EdgeS002G014082F00LogArgument = N3.frac (51791565595235953566844346356993042918441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1730434126268887950643228992819507091161 : Int) * 51791565595235953566844346356993042918441 + (-14530045434709207356202217393905599004643 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082F00LogArgument.num = (51791565595235953566844346356993042918441 : Int) ∧ q11EdgeS002G014082F00LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (1730434126268887950643228992819507091161) (-14530045434709207356202217393905599004643) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51791565595235953566844346356993042918441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51791565595235953566844346356993042918441 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51791565595235953566844346356993042918441 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49344315108500441100554730579888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51791565595235953566844346356993042918441 : Int) * 1 * (49344315108500441100554730579888200000000 : Int) = (51791565595235953566844346356993042918441 : Int) * 6168039388562555137569341322486025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082F00LogArgument / pow2z (3 : Int)) = N3.frac (51791565595235953566844346356993042918441) (49344315108500441100554730579888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49344315108500441100554730579888200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49344315108500441100554730579888199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51791565595235953566844346356993042918441 : Int) * 3 ≤ (4 : Int) * 49344315108500441100554730579888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42002563648293903701685883248573671244677 rfl
  have hBridge42 : (q11EdgeS002G014082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49344315108500441100554730579888200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49344315108500441100554730579888199999999 rfl
  have hInt45 : (2 : Int) * 49344315108500441100554730579888200000000 ≤ (51791565595235953566844346356993042918441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56686066568706978499423577911202728755323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G014082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51791565595235953566844346356993042918441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G014082F00LogDown_exact : rdn (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK) = q11EdgeS002G014082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogArgument = N3.frac (51791565595235953566844346356993042918441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49344315108500441100554730579888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51791565595235953566844346356993042918441 : Int) * 1 * (49344315108500441100554730579888200000000 : Int) = (51791565595235953566844346356993042918441 : Int) * 6168039388562555137569341322486025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK) = N3.frac (51791565595235953566844346356993042918441) (49344315108500441100554730579888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49344315108500441100554730579888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154042334308 : Int) * 49344315108500441100554730579888200000000 ≤ (51791565595235953566844346356993042918441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42000315948734654473947414298127918217216 rfl
  have hInt18 : (51791565595235953566844346356993042918441 : Int) * 1099511627776 < ((1154042334308 : Int)+1) * 49344315108500441100554730579888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7343999159765786626607316281760281782783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK)) = N3.frac (1154042334308) 1099511627776 := root129_rdn_cert (1154042334308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F00LogDown = N3.frac (288510583577) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154042334308 : Int) * 274877906944 = (288510583577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK)) = q11EdgeS002G014082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F00LogUp_exact : rup (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK) = q11EdgeS002G014082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogArgument = N3.frac (51791565595235953566844346356993042918441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49344315108500441100554730579888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51791565595235953566844346356993042918441 : Int) * 1 * (49344315108500441100554730579888200000000 : Int) = (51791565595235953566844346356993042918441 : Int) * 6168039388562555137569341322486025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK) = N3.frac (51791565595235953566844346356993042918441) (49344315108500441100554730579888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49344315108500441100554730579888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154042334309 : Int)-1) * 49344315108500441100554730579888200000000 < (51791565595235953566844346356993042918441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42000315948734654473947414298127918217215 rfl
  have hInt18 : (51791565595235953566844346356993042918441 : Int) * 1099511627776 ≤ (1154042334309 : Int) * 49344315108500441100554730579888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7343999159765786626607316281760281782784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK)) = N3.frac (1154042334309) 1099511627776 := root129_rup_cert (1154042334309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082F00LogUp = N3.frac (1154042334309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154042334309 : Int) * 1099511627776 = (1154042334309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082F00LogArgument / pow2z q11EdgeS002G014082F00LogK)) = q11EdgeS002G014082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082F00LogY_exact : logCoordinate q11EdgeS002G014082F00LogDown = q11EdgeS002G014082F00LogY := by
  have hBridge1 : q11EdgeS002G014082F00LogDown = N3.frac (288510583577) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((288510583577 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (13632676633 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082F00LogDown - (1 : Rat)) = N3.frac (13632676633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((288510583577 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563388490521 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082F00LogDown + (1 : Rat)) = N3.frac (563388490521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13632676633 : Int) * 274877906944 * (563388490521 : Int) = (13632676633 : Int) * 274877906944 * (563388490521 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082F00LogDown - (1 : Rat)) / (q11EdgeS002G014082F00LogDown + (1 : Rat))) = N3.frac (13632676633) (563388490521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082F00LogDown = ((q11EdgeS002G014082F00LogDown - (1 : Rat)) / (q11EdgeS002G014082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082F00LogDown = N3.frac (13632676633) (563388490521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt23 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13632676633 : Int) * 563388490521 = (13632676633 : Int) * 563388490521 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082F00LogDown = q11EdgeS002G014082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082F00LogH0 : Rat := ((1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572 : Rat) / 1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385)
def q11EdgeS002G014082F00LogH1 : Rat := ((1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083 : Rat) / 3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985)
def q11EdgeS002G014082F00LogH2 : Rat := ((2463316576432276803352721690133548674964107933103639705561588092778103392 : Rat) / 12311431489272863916487727955202373183662377931330380775933053387552261585)
def q11EdgeS002G014082F00LogH3 : Rat := ((1108721319653618172218892439216655179103291534935 : Rat) / 7757514701083564063799202788951312252695370789037)
def q11EdgeS002G014082F00LogH4 : Rat := ((388127239179606608146228 : Rat) / 3491472503766839975365851)
def q11EdgeS002G014082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F00LogP1 : Rat := ((185849872179944216689 : Rat) / 317406591251530906851441)
def q11EdgeS002G014082F00LogP2 : Rat := ((34540174989301603309961748735817786122721 : Rat) / 100746944169916416412976659596770288996043776481)
def q11EdgeS002G014082F00LogP3 : Rat := ((6419287106834609077302033290230773913050441663399164770290769 : Rat) / 31977744127981464718149942740785384892629553068390599418007930876759121)
def q11EdgeS002G014082F00LogP4 : Rat := ((1193023688291576012327771781019771612078941720512318977131301727158385046472443841 : Rat) / 10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361)
def q11EdgeS002G014082F00LogP5 : Rat := ((221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449 : Rat) / 3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201)
def q11EdgeS002G014082F00LogP6 : Rat := ((41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361 : Rat) / 1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641)
theorem q11EdgeS002G014082F00LogH6_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 6 0 = q11EdgeS002G014082F00LogH6 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082F00LogH5_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 5 1 = q11EdgeS002G014082F00LogH5 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185849872179944216689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317406591251530906851441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH6)) = q11EdgeS002G014082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 5 0 q11EdgeS002G014082F00LogH6 q11EdgeS002G014082F00LogH5 q11EdgeS002G014082F00LogH6_exact hBridge32
theorem q11EdgeS002G014082F00LogH4_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 4 2 = q11EdgeS002G014082F00LogH4 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH4 = N3.frac (388127239179606608146228) (3491472503766839975365851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3491472503766839975365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185849872179944216689 : Int) * (1 : Int) * (3491472503766839975365851 : Int) = (185849872179944216689 : Int) * 317406591251530906851441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH5) = N3.frac (185849872179944216689) (3491472503766839975365851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3491472503766839975365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3491472503766839975365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3491472503766839975365851 + (185849872179944216689 : Int) * 9) * (3491472503766839975365851 : Int) = (388127239179606608146228 : Int) * 9 * 3491472503766839975365851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH5)) = N3.frac (388127239179606608146228) (3491472503766839975365851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3491472503766839975365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3491472503766839975365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (388127239179606608146228 : Int) * 3491472503766839975365851 = (388127239179606608146228 : Int) * 3491472503766839975365851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH5)) = q11EdgeS002G014082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 4 1 q11EdgeS002G014082F00LogH5 q11EdgeS002G014082F00LogH4 q11EdgeS002G014082F00LogH5_exact hBridge32
theorem q11EdgeS002G014082F00LogH3_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 3 3 = q11EdgeS002G014082F00LogH3 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH3 = N3.frac (1108721319653618172218892439216655179103291534935) (7757514701083564063799202788951312252695370789037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F00LogH4 = N3.frac (388127239179606608146228) (3491472503766839975365851) := rfl
  have hInt19 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3491472503766839975365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1108216385869080580542743255564473178956481541291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185849872179944216689 : Int) * (388127239179606608146228 : Int) * (1108216385869080580542743255564473178956481541291 : Int) = (72133397791084525164169093168857163829999092 : Int) * 317406591251530906851441 * 3491472503766839975365851 := rfl
  have hBridge23 : ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH4) = N3.frac (72133397791084525164169093168857163829999092) (1108216385869080580542743255564473178956481541291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1108216385869080580542743255564473178956481541291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7757514701083564063799202788951312252695370789037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1108216385869080580542743255564473178956481541291 + (72133397791084525164169093168857163829999092 : Int) * 7) * (7757514701083564063799202788951312252695370789037 : Int) = (1108721319653618172218892439216655179103291534935 : Int) * 7 * 1108216385869080580542743255564473178956481541291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH4)) = N3.frac (1108721319653618172218892439216655179103291534935) (7757514701083564063799202788951312252695370789037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7757514701083564063799202788951312252695370789037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7757514701083564063799202788951312252695370789037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1108721319653618172218892439216655179103291534935 : Int) * 7757514701083564063799202788951312252695370789037 = (1108721319653618172218892439216655179103291534935 : Int) * 7757514701083564063799202788951312252695370789037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH4)) = q11EdgeS002G014082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 3 2 q11EdgeS002G014082F00LogH4 q11EdgeS002G014082F00LogH3 q11EdgeS002G014082F00LogH4_exact hBridge32
theorem q11EdgeS002G014082F00LogH2_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 2 4 = q11EdgeS002G014082F00LogH2 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH2 = N3.frac (2463316576432276803352721690133548674964107933103639705561588092778103392) (12311431489272863916487727955202373183662377931330380775933053387552261585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F00LogH3 = N3.frac (1108721319653618172218892439216655179103291534935) (7757514701083564063799202788951312252695370789037) := rfl
  have hInt19 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7757514701083564063799202788951312252695370789037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2462286297854572783297545591040474636732475586266076155186610677510452317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185849872179944216689 : Int) * (1108721319653618172218892439216655179103291534935 : Int) * (2462286297854572783297545591040474636732475586266076155186610677510452317 : Int) = (206055715540804011035219818614807646326469367512710074995483053530215 : Int) * 317406591251530906851441 * 7757514701083564063799202788951312252695370789037 := rfl
  have hBridge23 : ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH3) = N3.frac (206055715540804011035219818614807646326469367512710074995483053530215) (2462286297854572783297545591040474636732475586266076155186610677510452317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2462286297854572783297545591040474636732475586266076155186610677510452317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12311431489272863916487727955202373183662377931330380775933053387552261585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2462286297854572783297545591040474636732475586266076155186610677510452317 + (206055715540804011035219818614807646326469367512710074995483053530215 : Int) * 5) * (12311431489272863916487727955202373183662377931330380775933053387552261585 : Int) = (2463316576432276803352721690133548674964107933103639705561588092778103392 : Int) * 5 * 2462286297854572783297545591040474636732475586266076155186610677510452317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH3)) = N3.frac (2463316576432276803352721690133548674964107933103639705561588092778103392) (12311431489272863916487727955202373183662377931330380775933053387552261585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12311431489272863916487727955202373183662377931330380775933053387552261585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12311431489272863916487727955202373183662377931330380775933053387552261585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2463316576432276803352721690133548674964107933103639705561588092778103392 : Int) * 12311431489272863916487727955202373183662377931330380775933053387552261585 = (2463316576432276803352721690133548674964107933103639705561588092778103392 : Int) * 12311431489272863916487727955202373183662377931330380775933053387552261585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH3)) = q11EdgeS002G014082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 2 3 q11EdgeS002G014082F00LogH3 q11EdgeS002G014082F00LogH2 q11EdgeS002G014082F00LogH3_exact hBridge32
theorem q11EdgeS002G014082F00LogH1_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 1 5 = q11EdgeS002G014082F00LogH1 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH1 = N3.frac (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083) (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F00LogH2 = N3.frac (2463316576432276803352721690133548674964107933103639705561588092778103392) (12311431489272863916487727955202373183662377931330380775933053387552261585) := rfl
  have hInt19 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12311431489272863916487727955202373183662377931330380775933053387552261585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185849872179944216689 : Int) * (2463316576432276803352721690133548674964107933103639705561588092778103392 : Int) * (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) = (457807070868676432374807744599074077655150660077766269224724094631693206007791096764493909088 : Int) * 317406591251530906851441 * 12311431489272863916487727955202373183662377931330380775933053387552261585 := rfl
  have hBridge23 : ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH2) = N3.frac (457807070868676432374807744599074077655150660077766269224724094631693206007791096764493909088) (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 + (457807070868676432374807744599074077655150660077766269224724094631693206007791096764493909088 : Int) * 3) * (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) = (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083 : Int) * 3 * 3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH2)) = N3.frac (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083) (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083 : Int) * 3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 = (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083 : Int) * 3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH2)) = q11EdgeS002G014082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 1 4 q11EdgeS002G014082F00LogH2 q11EdgeS002G014082F00LogH1 q11EdgeS002G014082F00LogH2_exact hBridge32
theorem q11EdgeS002G014082F00LogH0_exact : hsum (q11EdgeS002G014082F00LogY ^ 2) 0 6 = q11EdgeS002G014082F00LogH0 := by
  have hBridge1 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt2 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge6 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge8 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082F00LogH0 = N3.frac (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572) (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082F00LogH1 = N3.frac (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083) (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985) := rfl
  have hInt19 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185849872179944216689 : Int) * (1303034307883154786990864375872275428646955214753202566893711560791051638603911498821741549307083 : Int) * (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) = (242168759566166395969366955308434014278153232971553275890896543531770216506376603064479585942761293776244321154508187 : Int) * 317406591251530906851441 * 3907729502436858331675468704383029063707900192279374401873460510089259836193711123174931166193985 := rfl
  have hBridge23 : ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH1) = N3.frac (242168759566166395969366955308434014278153232971553275890896543531770216506376603064479585942761293776244321154508187) (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 + (242168759566166395969366955308434014278153232971553275890896543531770216506376603064479585942761293776244321154508187 : Int) * 1) * (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) = (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572 : Int) * 1 * 1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH1)) = N3.frac (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572) (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572 : Int) * 1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 = (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572 : Int) * 1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082F00LogY ^ 2) * q11EdgeS002G014082F00LogH1)) = q11EdgeS002G014082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 0 5 q11EdgeS002G014082F00LogH1 q11EdgeS002G014082F00LogH0 q11EdgeS002G014082F00LogH1_exact hBridge32
theorem q11EdgeS002G014082F00LogP0_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F00LogP0 := by
  have hBridge1 : q11EdgeS002G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082F00LogP1_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F00LogP1 := by
  have hBridge1 : q11EdgeS002G014082F00LogP1 = N3.frac (185849872179944216689) (317406591251530906851441) := rfl
  have hBridge2 : q11EdgeS002G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt4 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge8 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge10 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (185849872179944216689 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 1 * 317406591251530906851441 := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogP0 * (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185849872179944216689 : Int) * 317406591251530906851441 = (185849872179944216689 : Int) * 317406591251530906851441 := rfl
  have hBridge19 : (q11EdgeS002G014082F00LogP0 * (q11EdgeS002G014082F00LogY ^ 2)) = q11EdgeS002G014082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 0 q11EdgeS002G014082F00LogP0 q11EdgeS002G014082F00LogP1 q11EdgeS002G014082F00LogP0_exact hBridge19
theorem q11EdgeS002G014082F00LogP2_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F00LogP2 := by
  have hBridge1 : q11EdgeS002G014082F00LogP2 = N3.frac (34540174989301603309961748735817786122721) (100746944169916416412976659596770288996043776481) := rfl
  have hBridge2 : q11EdgeS002G014082F00LogP1 = N3.frac (185849872179944216689) (317406591251530906851441) := rfl
  have hBridge3 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt4 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge8 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge10 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge9.trans hBridge8
  have hInt11 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100746944169916416412976659596770288996043776481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185849872179944216689 : Int) * (185849872179944216689 : Int) * (100746944169916416412976659596770288996043776481 : Int) = (34540174989301603309961748735817786122721 : Int) * 317406591251530906851441 * 317406591251530906851441 := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogP1 * (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (34540174989301603309961748735817786122721) (100746944169916416412976659596770288996043776481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100746944169916416412976659596770288996043776481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100746944169916416412976659596770288996043776481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34540174989301603309961748735817786122721 : Int) * 100746944169916416412976659596770288996043776481 = (34540174989301603309961748735817786122721 : Int) * 100746944169916416412976659596770288996043776481 := rfl
  have hBridge19 : (q11EdgeS002G014082F00LogP1 * (q11EdgeS002G014082F00LogY ^ 2)) = q11EdgeS002G014082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 1 q11EdgeS002G014082F00LogP1 q11EdgeS002G014082F00LogP2 q11EdgeS002G014082F00LogP1_exact hBridge19
theorem q11EdgeS002G014082F00LogP3_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F00LogP3 := by
  have hBridge1 : q11EdgeS002G014082F00LogP3 = N3.frac (6419287106834609077302033290230773913050441663399164770290769) (31977744127981464718149942740785384892629553068390599418007930876759121) := rfl
  have hBridge2 : q11EdgeS002G014082F00LogP2 = N3.frac (34540174989301603309961748735817786122721) (100746944169916416412976659596770288996043776481) := rfl
  have hBridge3 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt4 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge8 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge10 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge9.trans hBridge8
  have hInt11 : (100746944169916416412976659596770288996043776481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31977744127981464718149942740785384892629553068390599418007930876759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34540174989301603309961748735817786122721 : Int) * (185849872179944216689 : Int) * (31977744127981464718149942740785384892629553068390599418007930876759121 : Int) = (6419287106834609077302033290230773913050441663399164770290769 : Int) * 100746944169916416412976659596770288996043776481 * 317406591251530906851441 := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogP2 * (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (6419287106834609077302033290230773913050441663399164770290769) (31977744127981464718149942740785384892629553068390599418007930876759121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31977744127981464718149942740785384892629553068390599418007930876759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31977744127981464718149942740785384892629553068390599418007930876759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6419287106834609077302033290230773913050441663399164770290769 : Int) * 31977744127981464718149942740785384892629553068390599418007930876759121 = (6419287106834609077302033290230773913050441663399164770290769 : Int) * 31977744127981464718149942740785384892629553068390599418007930876759121 := rfl
  have hBridge19 : (q11EdgeS002G014082F00LogP2 * (q11EdgeS002G014082F00LogY ^ 2)) = q11EdgeS002G014082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 2 q11EdgeS002G014082F00LogP2 q11EdgeS002G014082F00LogP3 q11EdgeS002G014082F00LogP2_exact hBridge19
theorem q11EdgeS002G014082F00LogP4_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F00LogP4 := by
  have hBridge1 : q11EdgeS002G014082F00LogP4 = N3.frac (1193023688291576012327771781019771612078941720512318977131301727158385046472443841) (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361) := rfl
  have hBridge2 : q11EdgeS002G014082F00LogP3 = N3.frac (6419287106834609077302033290230773913050441663399164770290769) (31977744127981464718149942740785384892629553068390599418007930876759121) := rfl
  have hBridge3 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt4 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge8 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge10 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge9.trans hBridge8
  have hInt11 : (31977744127981464718149942740785384892629553068390599418007930876759121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6419287106834609077302033290230773913050441663399164770290769 : Int) * (185849872179944216689 : Int) * (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 : Int) = (1193023688291576012327771781019771612078941720512318977131301727158385046472443841 : Int) * 31977744127981464718149942740785384892629553068390599418007930876759121 * 317406591251530906851441 := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogP3 * (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (1193023688291576012327771781019771612078941720512318977131301727158385046472443841) (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193023688291576012327771781019771612078941720512318977131301727158385046472443841 : Int) * 10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 = (1193023688291576012327771781019771612078941720512318977131301727158385046472443841 : Int) * 10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 := rfl
  have hBridge19 : (q11EdgeS002G014082F00LogP3 * (q11EdgeS002G014082F00LogY ^ 2)) = q11EdgeS002G014082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 3 q11EdgeS002G014082F00LogP3 q11EdgeS002G014082F00LogP4 q11EdgeS002G014082F00LogP3_exact hBridge19
theorem q11EdgeS002G014082F00LogP5_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F00LogP5 := by
  have hBridge1 : q11EdgeS002G014082F00LogP5 = N3.frac (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449) (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201) := rfl
  have hBridge2 : q11EdgeS002G014082F00LogP4 = N3.frac (1193023688291576012327771781019771612078941720512318977131301727158385046472443841) (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361) := rfl
  have hBridge3 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt4 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge8 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge10 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge9.trans hBridge8
  have hInt11 : (10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193023688291576012327771781019771612078941720512318977131301727158385046472443841 : Int) * (185849872179944216689 : Int) * (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 : Int) = (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449 : Int) * 10149946759576255406949269362033841723916623876050323121749248078153921652451197722532288743361 * 317406591251530906851441 := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogP4 * (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449) (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449 : Int) * 3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 = (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449 : Int) * 3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 := rfl
  have hBridge19 : (q11EdgeS002G014082F00LogP4 * (q11EdgeS002G014082F00LogY ^ 2)) = q11EdgeS002G014082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 4 q11EdgeS002G014082F00LogP4 q11EdgeS002G014082F00LogP5 q11EdgeS002G014082F00LogP4_exact hBridge19
theorem q11EdgeS002G014082F00LogP6_exact : (q11EdgeS002G014082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F00LogP6 := by
  have hBridge1 : q11EdgeS002G014082F00LogP6 = N3.frac (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361) (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641) := rfl
  have hBridge2 : q11EdgeS002G014082F00LogP5 = N3.frac (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449) (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201) := rfl
  have hBridge3 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hInt4 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge8 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge10 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge9.trans hBridge8
  have hInt11 : (3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221723299976635013650436153723359684230466213009898195052694555300566578210046134402773121592287462449 : Int) * (185849872179944216689 : Int) * (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 : Int) = (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361 : Int) * 3221660002341621146195145815661621426840645819083146109780370415354637688007737716581457747076272334292808275002033201 * 317406591251530906851441 := rfl
  have hBridge15 : (q11EdgeS002G014082F00LogP5 * (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361) (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361 : Int) * 1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 = (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361 : Int) * 1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 := rfl
  have hBridge19 : (q11EdgeS002G014082F00LogP5 * (q11EdgeS002G014082F00LogY ^ 2)) = q11EdgeS002G014082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00LogY ^ 2) 5 q11EdgeS002G014082F00LogP5 q11EdgeS002G014082F00LogP6 q11EdgeS002G014082F00LogP5_exact hBridge19
def q11EdgeS002G014082F00LogPositive : QI := ⟨((584897933797 : Rat) / 274877906944), ((1169795867595 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082F00LogPositive_exact : logPos q11EdgeS002G014082F00LogArgument q11EdgeS002G014082F00LogK = q11EdgeS002G014082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082F00LogArgument q11EdgeS002G014082F00LogK q11EdgeS002G014082F00LogDown q11EdgeS002G014082F00LogUp q11EdgeS002G014082F00LogY q11EdgeS002G014082F00LogH0 q11EdgeS002G014082F00LogP6 q11EdgeS002G014082F00LogPositive
    q11EdgeS002G014082F00LogDown_exact q11EdgeS002G014082F00LogUp_exact q11EdgeS002G014082F00LogY_exact q11EdgeS002G014082F00LogH0_exact q11EdgeS002G014082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00LogDown = N3.frac (288510583577) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G014082F00LogUp = N3.frac (1154042334309) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082F00LogY = N3.frac (13632676633) (563388490521) := rfl
  have hBridge7 : q11EdgeS002G014082F00LogH0 = N3.frac (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572) (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385) := rfl
  have hBridge8 : q11EdgeS002G014082F00LogP6 = N3.frac (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361) (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (288510583577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288510583576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (563388490521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563388490520 rfl
  have hInt15 : (0 : Int) * 563388490521 ≤ (13632676633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13632676633 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G014082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13632676633 : Int) * (1240581269661090307681100505985032683347926793579982805541333506455067280099485397486925712210307609996507430196937290572 : Int) * (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) = (16912443286246217666826919283666631710018569807832446009645120209109950373855120493644729079856343336541464055256665589347235604076 : Int) * 563388490521 * 1240339100901524141285131139029724249333648640347011252265442609911535509882979020883861232624364848702731185875782782385 := rfl
  have hBridge21 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0) = N3.frac (16912443286246217666826919283666631710018569807832446009645120209109950373855120493644729079856343336541464055256665589347235604076) (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16912443286246217666826919283666631710018569807832446009645120209109950373855120493644729079856343336541464055256665589347235604076 : Int) * (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) = (33824886572492435333653838567333263420037139615664892019290240418219900747710240987289458159712686673082928110513331178694471208152 : Int) * 1 * 698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) = N3.frac (33824886572492435333653838567333263420037139615664892019290240418219900747710240987289458159712686673082928110513331178694471208152) (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (576107616416182071506319854390990690171632855543110348189252747670827585915518742645572850495031574864940948320478971307798975221863588772005476838955961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13632676633 : Int) * (41207246959973045813647571447037276869148513368467942732920668070099276920150709066749988458626485277658976382100806611361 : Int) * (576107616416182071506319854390990690171632855543110348189252747670827585915518742645572850495031574864940948320478971307798975221863588772005476838955961 : Int) = (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * 563388490521 * 1022576119514653047383317356562045396779063065028571122050021279424374643037914306028544347887121317682139267360759203676389324365616256692641 := rfl
  have hBridge31 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) = N3.frac (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513) (576107616416182071506319854390990690171632855543110348189252747670827585915518742645572850495031574864940948320478971307798975221863588772005476838955961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (563388490521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13632676633 : Int) * (13632676633 : Int) * (317406591251530906851441 : Int) = (185849872179944216689 : Int) * 563388490521 * 563388490521 := rfl
  have hBridge36 : (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) = N3.frac (185849872179944216689) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G014082F00LogY ^ 2) = (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogY) := pow_two q11EdgeS002G014082F00LogY
  have hBridge38 : (q11EdgeS002G014082F00LogY ^ 2) = N3.frac (185849872179944216689) (317406591251530906851441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 317406591251530906851441 - (185849872179944216689 : Int) * 1) * (317406591251530906851441 : Int) = (317220741379350962634752 : Int) * 1 * 317406591251530906851441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2)) = N3.frac (317220741379350962634752) (317406591251530906851441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (576107616416182071506319854390990690171632855543110348189252747670827585915518742645572850495031574864940948320478971307798975221863588772005476838955961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (317406591251530906851441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (575770290318287677652429509990726916754172716260943220919402564496605180835286149136116659698338012656352346578629514206051028801043505168101968489480192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (317220741379350962634752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * 317406591251530906851441 * (575770290318287677652429509990726916754172716260943220919402564496605180835286149136116659698338012656352346578629514206051028801043505168101968489480192 : Int) = (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * 576107616416182071506319854390990690171632855543110348189252747670827585915518742645572850495031574864940948320478971307798975221863588772005476838955961 * (317220741379350962634752 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))) = N3.frac (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513) (575770290318287677652429509990726916754172716260943220919402564496605180835286149136116659698338012656352346578629514206051028801043505168101968489480192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (575770290318287677652429509990726916754172716260943220919402564496605180835286149136116659698338012656352346578629514206051028801043505168101968489480192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * (287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 : Int) = (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * 1 * 575770290318287677652429509990726916754172716260943220919402564496605180835286149136116659698338012656352346578629514206051028801043505168101968489480192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2)))) = N3.frac (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513) (287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G014082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G014082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G014082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G014082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1154042334309 : Int) * 274877906944 - (288510583577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G014082F00LogUp - q11EdgeS002G014082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154042334308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (288510583577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1154042334308 : Int) = (1 : Int) * 1099511627776 * (288510583577 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G014082F00LogUp - q11EdgeS002G014082F00LogDown) / q11EdgeS002G014082F00LogDown) = N3.frac (1) (1154042334308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36945260295423459316030893557738310491726082626743856675661664555198832436930861236234152330643355812115942238795393828221607681400291581619876311408312320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((33824886572492435333653838567333263420037139615664892019290240418219900747710240987289458159712686673082928110513331178694471208152 : Int) * 287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 - (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * 698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585) * (36945260295423459316030893557738310491726082626743856675661664555198832436930861236234152330643355812115942238795393828221607681400291581619876311408312320 : Int) = (1788325932599750639214999380836664307821792907244402182108477293777068802126670225466752934648228274454959259786057152199089102605746588273958101238285549 : Int) * 698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 * 287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) = N3.frac (1788325932599750639214999380836664307821792907244402182108477293777068802126670225466752934648228274454959259786057152199089102605746588273958101238285549) (36945260295423459316030893557738310491726082626743856675661664555198832436930861236234152330643355812115942238795393828221607681400291581619876311408312320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G014082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (36945260295423459316030893557738310491726082626743856675661664555198832436930861236234152330643355812115942238795393828221607681400291581619876311408312320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3523374585668893748858537059568244027302368414568315188947836356658824199383817790625968201698623257838815902595080740759049194469479711687076216832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1788325932599750639214999380836664307821792907244402182108477293777068802126670225466752934648228274454959259786057152199089102605746588273958101238285549 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 36945260295423459316030893557738310491726082626743856675661664555198832436930861236234152330643355812115942238795393828221607681400291581619876311408312320) * (3523374585668893748858537059568244027302368414568315188947836356658824199383817790625968201698623257838815902595080740759049194469479711687076216832000000000000000000000 : Int) = (7497199531467241235190115798509825252369989976099112411290153540780540394656977548850151458354388041601534035687375871887691873205791382906650549827117151480499369348957 : Int) * 36945260295423459316030893557738310491726082626743856675661664555198832436930861236234152330643355812115942238795393828221607681400291581619876311408312320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogK : Rat) * L2.lo)) = N3.frac (7497199531467241235190115798509825252369989976099112411290153540780540394656977548850151458354388041601534035687375871887691873205791382906650549827117151480499369348957) (3523374585668893748858537059568244027302368414568315188947836356658824199383817790625968201698623257838815902595080740759049194469479711687076216832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((33824886572492435333653838567333263420037139615664892019290240418219900747710240987289458159712686673082928110513331178694471208152 : Int) * 287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 + (561765072741484827973551719763223081453992336805001041904669751441991618459534778332663804912936973119660044266964545741153017027513 : Int) * 698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585) * (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 : Int) = (5364977797799251918077557248520936241005013545950888319045005980671057208646606385010592350158526602681028909141132925899405541902802465042562126826041657 : Int) * 698792773791083996226870769479489733382954147578486687047629653610014624258261627926469115098271351517004267860589537177166578272585 * 287885145159143838826214754995363458377086358130471610459701282248302590417643074568058329849169006328176173289314757103025514400521752584050984244740096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) = N3.frac (5364977797799251918077557248520936241005013545950888319045005980671057208646606385010592350158526602681028909141132925899405541902802465042562126826041657) (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154042334308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5364977797799251918077557248520936241005013545950888319045005980671057208646606385010592350158526602681028909141132925899405541902802465042562126826041657 : Int) * 1154042334308 + (1 : Int) * 110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960) * (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 : Int) = (5364977797895293265601199862926804956247661973075609839291955033920367805657000661787263132550715567228265238129909032086722532285385076614561382774206777 : Int) * 110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 * 1154042334308 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogUp - q11EdgeS002G014082F00LogDown) / q11EdgeS002G014082F00LogDown)) = N3.frac (5364977797895293265601199862926804956247661973075609839291955033920367805657000661787263132550715567228265238129909032086722532285385076614561382774206777) (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G014082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10570123757006681246575611178704732081907105243704945566843509069976472598151453371877904605095869773516447707785242222277147583408439135061228650496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5364977797895293265601199862926804956247661973075609839291955033920367805657000661787263132550715567228265238129909032086722532285385076614561382774206777 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960) * (10570123757006681246575611178704732081907105243704945566843509069976472598151453371877904605095869773516447707785242222277147583408439135061228650496000000000000000000000 : Int) = (22491598594410882922287944313928869140768051106329453941423566729693864236392306487491291645851205096082744543065576843739867259385717488282051253915551050296694001029609 : Int) * 110835780886270377948092680673214931475178247880231570026984993665596497310792583708702456991930067436347826716386181484664823044200874744859628934224936960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogUp - q11EdgeS002G014082F00LogDown) / q11EdgeS002G014082F00LogDown)) + ((q11EdgeS002G014082F00LogK : Rat) * L2.hi)) = N3.frac (22491598594410882922287944313928869140768051106329453941423566729693864236392306487491291645851205096082744543065576843739867259385717488282051253915551050296694001029609) (10570123757006681246575611178704732081907105243704945566843509069976472598151453371877904605095869773516447707785242222277147583408439135061228650496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3523374585668893748858537059568244027302368414568315188947836356658824199383817790625968201698623257838815902595080740759049194469479711687076216832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339591735188 : Int) * 3523374585668893748858537059568244027302368414568315188947836356658824199383817790625968201698623257838815902595080740759049194469479711687076216832000000000000000000000 ≤ (7497199531467241235190115798509825252369989976099112411290153540780540394656977548850151458354388041601534035687375871887691873205791382906650549827117151480499369348957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623260595602060903000636424072314651609351170276578170891420165983692713883161374779513055842673185579777527759028266122591076436839284033562325356229914213152437829632 rfl
  have hInt114 : (7497199531467241235190115798509825252369989976099112411290153540780540394656977548850151458354388041601534035687375871887691873205791382906650549827117151480499369348957 : Int) * 1099511627776 < ((2339591735188 : Int)+1) * 3523374585668893748858537059568244027302368414568315188947836356658824199383817790625968201698623257838815902595080740759049194469479711687076216832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900113990066832845857900635495929375693017244291737018056416190675131485500656415846455145855950072259038374836052474636458118032640427653513891475770085786847562170367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogK : Rat) * L2.lo))) = N3.frac (2339591735188) 1099511627776 := root129_rdn_cert (2339591735188 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10570123757006681246575611178704732081907105243704945566843509069976472598151453371877904605095869773516447707785242222277147583408439135061228650496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339591735190 : Int)-1) * 10570123757006681246575611178704732081907105243704945566843509069976472598151453371877904605095869773516447707785242222277147583408439135061228650496000000000000000000000 < (22491598594410882922287944313928869140768051106329453941423566729693864236392306487491291645851205096082744543065576843739867259385717488282051253915551050296694001029609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7370323312117640914784761850373525347761241795646239005542511400586255650583329668948857166642602842957253588775700345370026482674113824731963448000468823439611562819583 rfl
  have hInt118 : (22491598594410882922287944313928869140768051106329453941423566729693864236392306487491291645851205096082744543065576843739867259385717488282051253915551050296694001029609 : Int) * 1099511627776 ≤ (2339591735190 : Int) * 10570123757006681246575611178704732081907105243704945566843509069976472598151453371877904605095869773516447707785242222277147583408439135061228650496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3199800444889040331790849328331206734145863448058706561300997669390216947568123702929047438453266930559194119009541876907121100734325310329265202495531176560388437180416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogUp - q11EdgeS002G014082F00LogDown) / q11EdgeS002G014082F00LogDown)) + ((q11EdgeS002G014082F00LogK : Rat) * L2.hi))) = N3.frac (2339591735190) 1099511627776 := root129_rup_cert (2339591735190 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G014082F00LogPositive.lo = N3.frac (584897933797) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G014082F00LogPositive.hi = N3.frac (1169795867595) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339591735188 : Int) * 274877906944 = (584897933797 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogK : Rat) * L2.lo))) = q11EdgeS002G014082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339591735190 : Int) * 549755813888 = (1169795867595 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082F00LogY * q11EdgeS002G014082F00LogP6) / ((1 : Rat) - (q11EdgeS002G014082F00LogY ^ 2))))) + ((q11EdgeS002G014082F00LogUp - q11EdgeS002G014082F00LogDown) / q11EdgeS002G014082F00LogDown)) + ((q11EdgeS002G014082F00LogK : Rat) * L2.hi))) = q11EdgeS002G014082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G014082F00LogValue : QI := ⟨((584897933797 : Rat) / 274877906944), ((1169795867595 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082F00LogValue_exact : logI q11EdgeS002G014082F00LogArgument = q11EdgeS002G014082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082F00LogArgument q11EdgeS002G014082F00LogK q11EdgeS002G014082F00LogPositive q11EdgeS002G014082F00LogValue q11EdgeS002G014082F00LogK_exact q11EdgeS002G014082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00LogArgument = N3.frac (51791565595235953566844346356993042918441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (51791565595235953566844346356993042918441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51791565595235953566844346356993042918440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F00LogPositive.lo = N3.frac (584897933797) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G014082F00LogPositive.hi = N3.frac (1169795867595) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G014082F00LogValue.lo = N3.frac (584897933797) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G014082F00LogValue.hi = N3.frac (1169795867595) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (584897933797 : Int) * 274877906944 = (584897933797 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G014082F00LogPositive.lo = q11EdgeS002G014082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1169795867595 : Int) * 549755813888 = (1169795867595 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G014082F00LogPositive.hi = q11EdgeS002G014082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082F00AtanMagnitude : Rat := ((227206570877033379021 : Rat) / 12989986356250000000)
def q11EdgeS002G014082F00AtanReduced : Rat := ((12989986356250000000 : Rat) / 227206570877033379021)
def q11EdgeS002G014082F00AtanRatio : Rat := ((12989986356250000000 : Rat) / 227206570877033379021)
def q11EdgeS002G014082F00AtanDown : Rat := ((62861918949 : Rat) / 1099511627776)
def q11EdgeS002G014082F00AtanUp : Rat := ((31430959475 : Rat) / 549755813888)
def q11EdgeS002G014082F00AtanIndex : Nat := 0
theorem q11EdgeS002G014082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082F00AtanArgument = q11EdgeS002G014082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082F00AtanArgument = N3.frac (227206570877033379021) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (227206570877033379021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227206570877033379021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082F00AtanMagnitude = N3.frac (227206570877033379021) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227206570877033379021 : Int) * 12989986356250000000 = (227206570877033379021 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082F00AtanArgument = q11EdgeS002G014082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082F00AtanMagnitude = q11EdgeS002G014082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G014082F00AtanMagnitude = N3.frac (227206570877033379021) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (227206570877033379021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214216584520783379020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (227206570877033379021 : Int) = (12989986356250000000 : Int) * 1 * (227206570877033379021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082F00AtanMagnitude) = N3.frac (12989986356250000000) (227206570877033379021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082F00AtanReduced = N3.frac (12989986356250000000) (227206570877033379021) := rfl
  have hInt14 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 227206570877033379021 = (12989986356250000000 : Int) * 227206570877033379021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082F00AtanMagnitude) = q11EdgeS002G014082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082F00AtanIndex_exact : atIdx q11EdgeS002G014082F00AtanReduced = q11EdgeS002G014082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G014082F00AtanReduced = N3.frac (12989986356250000000) (227206570877033379021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227206570877033379021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227206570877033379020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 227206570877033379021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123286680027033379020 rfl
  have hBridge13 : q11EdgeS002G014082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082F00AtanIndex]
theorem q11EdgeS002G014082F00AtanRatio_exact : (q11EdgeS002G014082F00AtanReduced - (q11EdgeS002G014082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082F00AtanReduced * ((q11EdgeS002G014082F00AtanIndex : Rat) / 4)) = q11EdgeS002G014082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G014082F00AtanReduced = N3.frac (12989986356250000000) (227206570877033379021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 227206570877033379021) * (227206570877033379021 : Int) = (12989986356250000000 : Int) * 227206570877033379021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082F00AtanReduced - ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (227206570877033379021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227206570877033379021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082F00AtanReduced * ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082F00AtanReduced * ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (227206570877033379021 : Int) = (12989986356250000000 : Int) * 227206570877033379021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F00AtanReduced - ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F00AtanReduced * ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (227206570877033379021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082F00AtanRatio = N3.frac (12989986356250000000) (227206570877033379021) := rfl
  have hInt35 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227206570877033379021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 227206570877033379021 = (12989986356250000000 : Int) * 227206570877033379021 := rfl
  have hBridge38 : ((q11EdgeS002G014082F00AtanReduced - ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082F00AtanReduced * ((q11EdgeS002G014082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082F00AtanDown_exact : rdn q11EdgeS002G014082F00AtanRatio = q11EdgeS002G014082F00AtanDown := by
  have hBridge1 : q11EdgeS002G014082F00AtanRatio = N3.frac (12989986356250000000) (227206570877033379021) := rfl
  have hInt2 : 0 < (227206570877033379021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62861918949 : Int) * 227206570877033379021 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196172413614301031071 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((62861918949 : Int)+1) * 227206570877033379021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31034157262732347949 rfl
  have hBridge5 : (rdn q11EdgeS002G014082F00AtanRatio) = N3.frac (62861918949) 1099511627776 := root129_rdn_cert (62861918949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62861918949 : Int) * 1099511627776 = (62861918949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082F00AtanRatio) = q11EdgeS002G014082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082F00AtanUp_exact : rup q11EdgeS002G014082F00AtanRatio = q11EdgeS002G014082F00AtanUp := by
  have hBridge1 : q11EdgeS002G014082F00AtanRatio = N3.frac (12989986356250000000) (227206570877033379021) := rfl
  have hInt2 : 0 < (227206570877033379021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62861918950 : Int)-1) * 227206570877033379021 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196172413614301031070 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (62861918950 : Int) * 227206570877033379021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31034157262732347950 rfl
  have hBridge5 : (rup q11EdgeS002G014082F00AtanRatio) = N3.frac (62861918950) 1099511627776 := root129_rup_cert (62861918950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082F00AtanUp = N3.frac (31430959475) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62861918950 : Int) * 549755813888 = (31430959475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082F00AtanRatio) = q11EdgeS002G014082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082F00AtanH0 : Rat := ((993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G014082F00AtanH1 : Rat := ((820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G014082F00AtanH2 : Rat := ((135730387857204925383902561362910562530071323281198627957302801146672444677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G014082F00AtanH3 : Rat := ((16035755576798825972509452582760281841866154526615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G014082F00AtanH4 : Rat := ((13262619428075365114386527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082F00AtanP1 : Rat := ((3951620853950645264601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082F00AtanP2 : Rat := ((15615307373377626912709755068414305303689201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082F00AtanP3 : Rat := ((61705774257488305561708399304394834318493362625427671146111273801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082F00AtanP4 : Rat := ((243837824365061681757702333542870743028769006905612491564911651897906337067740804018401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082F00AtanP5 : Rat := ((963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082F00AtanP6 : Rat := ((3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082F00AtanH6_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 6 0 = q11EdgeS002G014082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082F00AtanH5_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 5 1 = q11EdgeS002G014082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3951620853950645264601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH6)) = q11EdgeS002G014082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F00AtanDown ^ 2) 5 0 q11EdgeS002G014082F00AtanH6 q11EdgeS002G014082F00AtanH5 q11EdgeS002G014082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60c54b23df124f23 : q11EdgeS002G014082F00AtanH4 = N3.frac (13262619428075365114386527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanH4_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 4 2 = q11EdgeS002G014082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH4 = N3.frac (13262619428075365114386527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60c54b23df124f23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3951620853950645264601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3951620853950645264601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH5) = N3.frac (-3951620853950645264601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3951620853950645264601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262619428075365114386527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH5)) = N3.frac (13262619428075365114386527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262619428075365114386527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262619428075365114386527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH5)) = q11EdgeS002G014082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F00AtanDown ^ 2) 4 1 q11EdgeS002G014082F00AtanH5 q11EdgeS002G014082F00AtanH4 q11EdgeS002G014082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c3c718ea09f5403 : q11EdgeS002G014082F00AtanH3 = N3.frac (16035755576798825972509452582760281841866154526615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanH3_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 3 3 = q11EdgeS002G014082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH3 = N3.frac (16035755576798825972509452582760281841866154526615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c3c718ea09f5403
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F00AtanH4 = N3.frac (13262619428075365114386527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60c54b23df124f23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3951620853950645264601 : Int) * (13262619428075365114386527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5823204834443732533011511016975910621300492303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH4) = N3.frac (-5823204834443732533011511016975910621300492303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5823204834443732533011511016975910621300492303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16035755576798825972509452582760281841866154526615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH4)) = N3.frac (16035755576798825972509452582760281841866154526615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16035755576798825972509452582760281841866154526615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16035755576798825972509452582760281841866154526615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH4)) = q11EdgeS002G014082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F00AtanDown ^ 2) 3 2 q11EdgeS002G014082F00AtanH4 q11EdgeS002G014082F00AtanH3 q11EdgeS002G014082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_24e977230eac2e5c : q11EdgeS002G014082F00AtanH2 = N3.frac (135730387857204925383902561362910562530071323281198627957302801146672444677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanH2_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 2 4 = q11EdgeS002G014082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH2 = N3.frac (135730387857204925383902561362910562530071323281198627957302801146672444677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24e977230eac2e5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F00AtanH3 = N3.frac (16035755576798825972509452582760281841866154526615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c3c718ea09f5403
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3951620853950645264601 : Int) * (16035755576798825972509452582760281841866154526615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-63367226146133598802269238858832637728987355644806363612175270571855615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH3) = N3.frac (-63367226146133598802269238858832637728987355644806363612175270571855615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-63367226146133598802269238858832637728987355644806363612175270571855615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135730387857204925383902561362910562530071323281198627957302801146672444677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH3)) = N3.frac (135730387857204925383902561362910562530071323281198627957302801146672444677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135730387857204925383902561362910562530071323281198627957302801146672444677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135730387857204925383902561362910562530071323281198627957302801146672444677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH3)) = q11EdgeS002G014082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F00AtanDown ^ 2) 2 3 q11EdgeS002G014082F00AtanH3 q11EdgeS002G014082F00AtanH2 q11EdgeS002G014082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2977acdf7bf43978 : q11EdgeS002G014082F00AtanH1 = N3.frac (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanH1_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 1 5 = q11EdgeS002G014082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH1 = N3.frac (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2977acdf7bf43978
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F00AtanH2 = N3.frac (135730387857204925383902561362910562530071323281198627957302801146672444677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24e977230eac2e5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3951620853950645264601 : Int) * (135730387857204925383902561362910562530071323281198627957302801146672444677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-536355031171340419920247325697649991620636031559186290211123823849411421472478961861642198978877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH2) = N3.frac (-536355031171340419920247325697649991620636031559186290211123823849411421472478961861642198978877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-536355031171340419920247325697649991620636031559186290211123823849411421472478961861642198978877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH2)) = N3.frac (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH2)) = q11EdgeS002G014082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F00AtanDown ^ 2) 1 4 q11EdgeS002G014082F00AtanH2 q11EdgeS002G014082F00AtanH1 q11EdgeS002G014082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6158410ab92b2c62 : q11EdgeS002G014082F00AtanH0 = N3.frac (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanH0_exact : hsum (-q11EdgeS002G014082F00AtanDown ^ 2) 0 6 = q11EdgeS002G014082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge8 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (-3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082F00AtanH0 = N3.frac (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6158410ab92b2c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082F00AtanH1 = N3.frac (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2977acdf7bf43978
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3951620853950645264601 : Int) * (820745943736036360462322614898184614147179333012633757558977647540006360161129174873255476873645129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1081092262354241418140760170078605496679554533551282417937132120770177491391353450148146507950894030443031282300526592843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH1) = N3.frac (-1081092262354241418140760170078605496679554533551282417937132120770177491391353450148146507950894030443031282300526592843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1081092262354241418140760170078605496679554533551282417937132120770177491391353450148146507950894030443031282300526592843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH1)) = N3.frac (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082F00AtanDown ^ 2)) * q11EdgeS002G014082F00AtanH1)) = q11EdgeS002G014082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082F00AtanDown ^ 2) 0 5 q11EdgeS002G014082F00AtanH1 q11EdgeS002G014082F00AtanH0 q11EdgeS002G014082F00AtanH1_exact hBridge33
theorem q11EdgeS002G014082F00AtanP0_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e77b8aa9ecbcef82 : q11EdgeS002G014082F00AtanP1 = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanP1_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP1 = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e77b8aa9ecbcef82
  have hBridge2 : q11EdgeS002G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge10 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3951620853950645264601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00AtanP0 * (q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3951620853950645264601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3951620853950645264601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F00AtanP0 * (q11EdgeS002G014082F00AtanDown ^ 2)) = q11EdgeS002G014082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00AtanDown ^ 2) 0 q11EdgeS002G014082F00AtanP0 q11EdgeS002G014082F00AtanP1 q11EdgeS002G014082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7343228a06993a97 : q11EdgeS002G014082F00AtanP2 = N3.frac (15615307373377626912709755068414305303689201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanP2_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP2 = N3.frac (15615307373377626912709755068414305303689201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7343228a06993a97
  have hBridge2 : q11EdgeS002G014082F00AtanP1 = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e77b8aa9ecbcef82
  have hBridge3 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge10 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3951620853950645264601 : Int) * (3951620853950645264601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15615307373377626912709755068414305303689201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00AtanP1 * (q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (15615307373377626912709755068414305303689201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15615307373377626912709755068414305303689201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15615307373377626912709755068414305303689201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F00AtanP1 * (q11EdgeS002G014082F00AtanDown ^ 2)) = q11EdgeS002G014082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00AtanDown ^ 2) 1 q11EdgeS002G014082F00AtanP1 q11EdgeS002G014082F00AtanP2 q11EdgeS002G014082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0de30623dbc044b5 : q11EdgeS002G014082F00AtanP3 = N3.frac (61705774257488305561708399304394834318493362625427671146111273801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanP3_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP3 = N3.frac (61705774257488305561708399304394834318493362625427671146111273801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0de30623dbc044b5
  have hBridge2 : q11EdgeS002G014082F00AtanP2 = N3.frac (15615307373377626912709755068414305303689201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7343228a06993a97
  have hBridge3 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge10 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15615307373377626912709755068414305303689201 : Int) * (3951620853950645264601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (61705774257488305561708399304394834318493362625427671146111273801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00AtanP2 * (q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (61705774257488305561708399304394834318493362625427671146111273801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61705774257488305561708399304394834318493362625427671146111273801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (61705774257488305561708399304394834318493362625427671146111273801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F00AtanP2 * (q11EdgeS002G014082F00AtanDown ^ 2)) = q11EdgeS002G014082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00AtanDown ^ 2) 2 q11EdgeS002G014082F00AtanP2 q11EdgeS002G014082F00AtanP3 q11EdgeS002G014082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_00620b26b13d9046 : q11EdgeS002G014082F00AtanP4 = N3.frac (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanP4_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP4 = N3.frac (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00620b26b13d9046
  have hBridge2 : q11EdgeS002G014082F00AtanP3 = N3.frac (61705774257488305561708399304394834318493362625427671146111273801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0de30623dbc044b5
  have hBridge3 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge10 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61705774257488305561708399304394834318493362625427671146111273801 : Int) * (3951620853950645264601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00AtanP3 * (q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F00AtanP3 * (q11EdgeS002G014082F00AtanDown ^ 2)) = q11EdgeS002G014082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00AtanDown ^ 2) 3 q11EdgeS002G014082F00AtanP3 q11EdgeS002G014082F00AtanP4 q11EdgeS002G014082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_772600e61436df25 : q11EdgeS002G014082F00AtanP5 = N3.frac (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanP5_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP5 = N3.frac (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_772600e61436df25
  have hBridge2 : q11EdgeS002G014082F00AtanP4 = N3.frac (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00620b26b13d9046
  have hBridge3 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge10 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243837824365061681757702333542870743028769006905612491564911651897906337067740804018401 : Int) * (3951620853950645264601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00AtanP4 * (q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F00AtanP4 * (q11EdgeS002G014082F00AtanDown ^ 2)) = q11EdgeS002G014082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00AtanDown ^ 2) 4 q11EdgeS002G014082F00AtanP4 q11EdgeS002G014082F00AtanP5 q11EdgeS002G014082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a9139ab6ef80832 : q11EdgeS002G014082F00AtanP6 = N3.frac (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanP6_exact : (q11EdgeS002G014082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G014082F00AtanP6 = N3.frac (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a9139ab6ef80832
  have hBridge2 : q11EdgeS002G014082F00AtanP5 = N3.frac (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_772600e61436df25
  have hBridge3 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62861918949 : Int) * (62861918949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3951620853950645264601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082F00AtanDown ^ 2) = (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanDown) := pow_two q11EdgeS002G014082F00AtanDown
  have hBridge10 : (q11EdgeS002G014082F00AtanDown ^ 2) = N3.frac (3951620853950645264601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (963554631742932499328242461869006387276745501892044913130285470018140026483404608397776738413410302717923001 : Int) * (3951620853950645264601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082F00AtanP5 * (q11EdgeS002G014082F00AtanDown ^ 2)) = N3.frac (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082F00AtanP5 * (q11EdgeS002G014082F00AtanDown ^ 2)) = q11EdgeS002G014082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082F00AtanDown ^ 2) 5 q11EdgeS002G014082F00AtanP5 q11EdgeS002G014082F00AtanP6 q11EdgeS002G014082F00AtanP5_exact hBridge19
def q11EdgeS002G014082F00AtanSeries : QI := ⟨((981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Rat) / (5005 * 2 ^ 520)), ((981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G014082F00AtanShifted : QI := ⟨((981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Rat) / (5005 * 2 ^ 520)), ((981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G014082F00AtanPositive : QI := ⟨((495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423 : Rat) / (95462799072265625 * 2 ^ 520)), ((495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G014082F00AtanValue : QI := ⟨((1664315265551 : Rat) / 1099511627776), ((1664315265553 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4abb3bc3028c227 : q11EdgeS002G014082F00AtanSeries.lo = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbf5be5527bdcfb4 : q11EdgeS002G014082F00AtanSeries.hi = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanSeries_exact : atser q11EdgeS002G014082F00AtanRatio = q11EdgeS002G014082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082F00AtanRatio q11EdgeS002G014082F00AtanDown q11EdgeS002G014082F00AtanUp q11EdgeS002G014082F00AtanH0 q11EdgeS002G014082F00AtanP6 q11EdgeS002G014082F00AtanSeries
    q11EdgeS002G014082F00AtanDown_exact q11EdgeS002G014082F00AtanUp_exact q11EdgeS002G014082F00AtanH0_exact q11EdgeS002G014082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00AtanDown = N3.frac (62861918949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082F00AtanUp = N3.frac (31430959475) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082F00AtanH0 = N3.frac (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6158410ab92b2c62
  have hBridge7 : q11EdgeS002G014082F00AtanP6 = N3.frac (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a9139ab6ef80832
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62861918949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62861918949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (62861918949 : Int) * (993085110801105565599388121051080966120257175705699770021866720147379156985092506482265314504902171072379689927207258356917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (62427235744637782524301538669506452381088221566247350820442525719585013901168832343755419306321154341126064480757854384757019367520233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanH0) = N3.frac (62427235744637782524301538669506452381088221566247350820442525719585013901168832343755419306321154341126064480757854384757019367520233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62861918949 : Int) * (3807602576716106447567670583797202304268726637284216440998509151746304706757854286727138799838405541214326305753999273750788987601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) = N3.frac (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) / (13 : Rat)) = N3.frac (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((62427235744637782524301538669506452381088221566247350820442525719585013901168832343755419306321154341126064480757854384757019367520233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanH0) - ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) / (13 : Rat))) = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((62427235744637782524301538669506452381088221566247350820442525719585013901168832343755419306321154341126064480757854384757019367520233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (239353204567531438089855226431391243903896730588397735391021522926910948286469448741393605714114983429207459269946494679126960563375827951349 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (981108662805204876409830324813525486678189346292374120181397076130740844497274709812840407808875863572735691155834776816762111131446693859050337797115392036469 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanH0) + ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) / (13 : Rat))) = N3.frac (981108662805204876409830324813525486678189346292374120181397076130740844497274709812840407808875863572735691155834776816762111131446693859050337797115392036469) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31430959475 : Int) * 1099511627776 - (62861918949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082F00AtanUp - q11EdgeS002G014082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((981108662805204876409830324813525486678189346292374120181397076130740844497274709812840407808875863572735691155834776816762111131446693859050337797115392036469 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanH0) + ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F00AtanUp - q11EdgeS002G014082F00AtanDown)) = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082F00AtanSeries.lo = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4abb3bc3028c227
  have hBridge52 : q11EdgeS002G014082F00AtanSeries.hi = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf5be5527bdcfb4
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanH0) - ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) / (13 : Rat))) = q11EdgeS002G014082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanH0) + ((q11EdgeS002G014082F00AtanDown * q11EdgeS002G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G014082F00AtanUp - q11EdgeS002G014082F00AtanDown)) = q11EdgeS002G014082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3c9b6fd9bb76adb6 : q11EdgeS002G014082F00AtanShifted.lo = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7466a94f93c1f456 : q11EdgeS002G014082F00AtanShifted.hi = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanShifted_exact : atanS q11EdgeS002G014082F00AtanReduced = q11EdgeS002G014082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082F00AtanReduced q11EdgeS002G014082F00AtanRatio q11EdgeS002G014082F00AtanIndex q11EdgeS002G014082F00AtanSeries q11EdgeS002G014082F00AtanShifted
    q11EdgeS002G014082F00AtanIndex_exact q11EdgeS002G014082F00AtanRatio_exact q11EdgeS002G014082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00AtanSeries.lo = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4abb3bc3028c227
  have hBridge5 : q11EdgeS002G014082F00AtanSeries.hi = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf5be5527bdcfb4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082F00AtanSeries.lo) = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082F00AtanSeries.hi) = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082F00AtanShifted.lo = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c9b6fd9bb76adb6
  have hBridge17 : q11EdgeS002G014082F00AtanShifted.hi = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7466a94f93c1f456
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082F00AtanSeries.lo) = q11EdgeS002G014082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082F00AtanSeries.hi) = q11EdgeS002G014082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a4b0a683710d1cb4 : q11EdgeS002G014082F00AtanPositive.lo = N3.frac (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00533a075e84cfcb : q11EdgeS002G014082F00AtanPositive.hi = N3.frac (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082F00AtanPositive_exact : atanP q11EdgeS002G014082F00AtanMagnitude = q11EdgeS002G014082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082F00AtanMagnitude q11EdgeS002G014082F00AtanReduced q11EdgeS002G014082F00AtanShifted q11EdgeS002G014082F00AtanPositive
    q11EdgeS002G014082F00AtanReduced_exact q11EdgeS002G014082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00AtanMagnitude = N3.frac (227206570877033379021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (227206570877033379021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214216584520783379020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082F00AtanShifted.lo = N3.frac (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c9b6fd9bb76adb6
  have hBridge24 : q11EdgeS002G014082F00AtanShifted.hi = N3.frac (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7466a94f93c1f456
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (981108662820829227904161865931590380813304143652645853885435256740790925080199695365633334737577995618568468471489710607024751279038410977325175665073374367349 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F00AtanShifted.hi) = N3.frac (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (981108662805204692107862807814318157489664994121116314180914523064484593410702056091410227227400332699659291287297536327018473272645790931290703997727869497739 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F00AtanShifted.lo) = N3.frac (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082F00AtanPositive.lo = N3.frac (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4b0a683710d1cb4
  have hBridge46 : q11EdgeS002G014082F00AtanPositive.hi = N3.frac (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00533a075e84cfcb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082F00AtanShifted.hi) = q11EdgeS002G014082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082F00AtanShifted.lo) = q11EdgeS002G014082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082F00AtanValue_exact : atanI q11EdgeS002G014082F00AtanArgument = q11EdgeS002G014082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082F00AtanArgument q11EdgeS002G014082F00AtanMagnitude q11EdgeS002G014082F00AtanPositive q11EdgeS002G014082F00AtanValue
    q11EdgeS002G014082F00AtanMagnitude_exact q11EdgeS002G014082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00AtanArgument = N3.frac (227206570877033379021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (227206570877033379021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227206570877033379021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082F00AtanPositive.lo = N3.frac (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4b0a683710d1cb4
  have hBridge10 : q11EdgeS002G014082F00AtanPositive.hi = N3.frac (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00533a075e84cfcb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1664315265551 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185049180847096770553129761833352530328866954832356476588777777444110654766326265949472289394400551794821277664748957005277047105316968012104602774672930808901416527748661248 rfl
  have hInt13 : (495984014632404067224493871743820120697895965851976660704439958146547834025365998888156712615787440054486211519732667430834838733223162159262902719872413354229073910036187423 : Int) * 1099511627776 < ((1664315265551 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142617219003307030635190526819090144808018913976554308838499688502312338253781656994343046847422454335982479416419806102745600274926159832533582837023606791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G014082F00AtanPositive.lo) = N3.frac (1664315265551) 1099511627776 := root129_rdn_cert (1664315265551 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1664315265553 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185053047740859675987442081734414370852910594819023074036919492124733325012153493918361757885483623881845286543045785851539125280219273157255937041578909887319828135344603135 rfl
  have hInt17 : (495984014632702081596026213488045746258319820360949505254298138056623011038849921146672685069714305332178867172503065082491174527723103494601952260243201153593446783895451361 : Int) * 1099511627776 ≤ (1664315265553 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142613352109544125200878206918028304283975273989887711390357973821689668007954429025453578356339382248958470538122977256483522100023854687382248570117627712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G014082F00AtanPositive.hi) = N3.frac (1664315265553) 1099511627776 := root129_rup_cert (1664315265553 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082F00AtanValue.lo = N3.frac (1664315265551) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082F00AtanValue.hi = N3.frac (1664315265553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664315265551 : Int) * 1099511627776 = (1664315265551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082F00AtanPositive.lo) = q11EdgeS002G014082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664315265553 : Int) * 1099511627776 = (1664315265553 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082F00AtanPositive.hi) = q11EdgeS002G014082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082F00 : EV := ⟨⟨((239304643899 : Rat) / 549755813888), ((239304643901 : Rat) / 549755813888)⟩, ⟨((584897933797 : Rat) / 549755813888), ((1169795867595 : Rat) / 1099511627776)⟩, ⟨((1664315265551 : Rat) / 1099511627776), ((1664315265553 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082F00AtU_exact : edge q11EdgeS002G014082F00U q11EdgeS002G014082Y = q11EdgeS002G014082F00 := by
  refine q11Edge082_exact q11EdgeS002G014082F00U q11EdgeS002G014082Y q11EdgeS002G014082F00LogArgument q11EdgeS002G014082F00AtanArgument q11EdgeS002G014082F00LogValue q11EdgeS002G014082F00AtanValue q11EdgeS002G014082F00
    q11EdgeS002G014082F00LogArgument_exact q11EdgeS002G014082F00AtanArgument_exact q11EdgeS002G014082F00LogValue_exact q11EdgeS002G014082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082F00U = N3.frac (227206570877033379021) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (227206570877033379021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227206570877033379021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082F00LogValue.lo = N3.frac (584897933797) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G014082F00LogValue.hi = N3.frac (1169795867595) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (584897933797 : Int) * (549755813888 : Int) = (584897933797 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) = N3.frac (584897933797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1169795867595 : Int) * (1099511627776 : Int) = (1169795867595 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) = N3.frac (1169795867595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082F00AtanValue.lo = N3.frac (1664315265551) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082F00AtanValue.hi = N3.frac (1664315265553) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((584897933797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35142119909 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) - (1 : Rat)) = N3.frac (35142119909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43176098924153925816559861760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227206570877033379021 : Int) * (35142119909 : Int) * (43176098924153925816559861760000 : Int) = (7984520557873414299751427029089 : Int) * 78536866429483645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) - (1 : Rat))) = N3.frac (7984520557873414299751427029089) (43176098924153925816559861760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1664315265551 : Int) * (1079402473103848145413996544 : Int) = (270242907400076070481796875 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.lo) = N3.frac (270242907400076070481796875) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43176098924153925816559861760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43176098924153925816559861760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7984520557873414299751427029089 : Int) * 1079402473103848145413996544 + (270242907400076070481796875 : Int) * 43176098924153925816559861760000) * (43176098924153925816559861760000 : Int) = (18794236853876457119023302029089 : Int) * 43176098924153925816559861760000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.lo)) = N3.frac (18794236853876457119023302029089) (43176098924153925816559861760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1169795867595 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70284239819 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) - (1 : Rat)) = N3.frac (70284239819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227206570877033379021 : Int) * (70284239819 : Int) * (86352197848307851633119723520000 : Int) = (15969041115974035170379887437199 : Int) * 78536866429483645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) - (1 : Rat))) = N3.frac (15969041115974035170379887437199) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1664315265553 : Int) * (1079402473103848145413996544 : Int) = (270242907400400820140703125 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.hi) = N3.frac (270242907400400820140703125) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15969041115974035170379887437199 : Int) * 1079402473103848145413996544 + (270242907400400820140703125 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (37588473708006100781636137437199 : Int) * 86352197848307851633119723520000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.hi)) = N3.frac (37588473708006100781636137437199) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43176098924153925816559861760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (478609287798 : Int) * 43176098924153925816559861760000 ≤ (18794236853876457119023302029089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28087967751733157891195287896064 rfl
  have hInt80 : (18794236853876457119023302029089 : Int) * 1099511627776 < ((478609287798 : Int)+1) * 43176098924153925816559861760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15088131172420767925364573863935 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.lo))) = N3.frac (478609287798) 1099511627776 := root129_rdn_cert (478609287798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((478609287802 : Int)-1) * 86352197848307851633119723520000 < (37588473708006100781636137437199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75500890631649784446696684519423 rfl
  have hInt84 : (37588473708006100781636137437199 : Int) * 1099511627776 ≤ (478609287802 : Int) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10851307216658067186423039000576 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.hi))) = N3.frac (478609287802) 1099511627776 := root129_rup_cert (478609287802 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082F00.g.lo = N3.frac (239304643899) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (478609287798 : Int) * 549755813888 = (239304643899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.lo))) = q11EdgeS002G014082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082F00.g.hi = N3.frac (239304643901) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (478609287802 : Int) * 549755813888 = (239304643901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082F00AtanValue.hi))) = q11EdgeS002G014082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082F00.l.lo = N3.frac (584897933797) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (584897933797 : Int) * 549755813888 = (584897933797 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.lo) = q11EdgeS002G014082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082F00.l.hi = N3.frac (1169795867595) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1169795867595 : Int) * 1099511627776 = (1169795867595 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082F00LogValue.hi) = q11EdgeS002G014082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082F00.a.lo = N3.frac (1664315265551) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1664315265551 : Int) * 1099511627776 = (1664315265551 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082F00AtanValue.lo = q11EdgeS002G014082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082F00.a.hi = N3.frac (1664315265553) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1664315265553 : Int) * 1099511627776 = (1664315265553 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082F00AtanValue.hi = q11EdgeS002G014082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082F00_exact : edge (q11EdgeS002G014082X + frequencyEdge 0) q11EdgeS002G014082Y = q11EdgeS002G014082F00 := by
  rw [q11EdgeS002G014082F00U_exact]
  exact q11EdgeS002G014082F00AtU_exact

end Li2Lean.P0.Q11Data
end
