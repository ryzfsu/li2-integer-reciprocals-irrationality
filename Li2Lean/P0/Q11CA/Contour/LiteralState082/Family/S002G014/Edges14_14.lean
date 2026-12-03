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
def q11EdgeS002G014082E0U : Rat := ((187938137662291556521 : Rat) / 78536866429483645000)
def q11EdgeS002G014082E0LogArgument : Rat := ((35489483333506013157318051093008937623441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082E0AtanArgument : Rat := ((187938137662291556521 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082E0U_exact : q11EdgeS002G014082X = q11EdgeS002G014082E0U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082E0U = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187938137662291556521 : Int) * 78536866429483645000 = (187938137662291556521 : Int) * 78536866429483645000 := rfl
  have hBridge6 : q11EdgeS002G014082X = q11EdgeS002G014082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G014082E0LogArgument_exact : q11EdgeS002G014082E0U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082E0LogArgument := by
  have hBridge1 : q11EdgeS002G014082E0U = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187938137662291556521 : Int) * (187938137662291556521 : Int) * (6168039388562555137569341322486025000000 : Int) = (35320743587970452005403988593008937623441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082E0U * q11EdgeS002G014082E0U) = N3.frac (35320743587970452005403988593008937623441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0U ^ 2) = (q11EdgeS002G014082E0U * q11EdgeS002G014082E0U) := pow_two q11EdgeS002G014082E0U
  have hBridge8 : (q11EdgeS002G014082E0U ^ 2) = N3.frac (35320743587970452005403988593008937623441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35320743587970452005403988593008937623441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (35489483333506013157318051093008937623441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082E0U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (35489483333506013157318051093008937623441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082E0LogArgument = N3.frac (35489483333506013157318051093008937623441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35489483333506013157318051093008937623441 : Int) * 6168039388562555137569341322486025000000 = (35489483333506013157318051093008937623441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082E0U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082E0AtanArgument_exact : q11EdgeS002G014082E0U / q11EdgeS002G014082Y = q11EdgeS002G014082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G014082E0U = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187938137662291556521 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (187938137662291556521 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082E0U / q11EdgeS002G014082Y) = N3.frac (187938137662291556521) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082E0AtanArgument = N3.frac (187938137662291556521) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187938137662291556521 : Int) * 12989986356250000000 = (187938137662291556521 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082E0U / q11EdgeS002G014082Y) = q11EdgeS002G014082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082E0LogK : Int := 3
def q11EdgeS002G014082E0LogDown : Rat := ((790792201759 : Rat) / 1099511627776)
def q11EdgeS002G014082E0LogUp : Rat := ((24712256305 : Rat) / 34359738368)
def q11EdgeS002G014082E0LogY : Rat := ((-308719426017 : Rat) / 1890303829535)
theorem q11EdgeS002G014082E0LogK_exact : logRed q11EdgeS002G014082E0LogArgument = q11EdgeS002G014082E0LogK := by
  have hBridge1 : q11EdgeS002G014082E0LogArgument = N3.frac (35489483333506013157318051093008937623441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (98277335401296573781947364760973786161 : Int) * 35489483333506013157318051093008937623441 + (-565465237341572870030490824316946563243 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082E0LogArgument.num = (35489483333506013157318051093008937623441 : Int) ∧ q11EdgeS002G014082E0LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (98277335401296573781947364760973786161) (-565465237341572870030490824316946563243) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35489483333506013157318051093008937623441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35489483333506013157318051093008937623441 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35489483333506013157318051093008937623441 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35489483333506013157318051093008937623441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (35489483333506013157318051093008937623441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082E0LogArgument / pow2z (2 : Int)) = N3.frac (35489483333506013157318051093008937623441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24672157554250220550277365289944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24672157554250220550277365289944099999999 rfl
  have hInt41 : (4 : Int) * 24672157554250220550277365289944100000000 < (35489483333506013157318051093008937623441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7779819783517157270844692119250412870322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G014082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35489483333506013157318051093008937623441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G014082E0LogDown_exact : rdn (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK) = q11EdgeS002G014082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogArgument = N3.frac (35489483333506013157318051093008937623441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49344315108500441100554730579888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35489483333506013157318051093008937623441 : Int) * 1 * (49344315108500441100554730579888200000000 : Int) = (35489483333506013157318051093008937623441 : Int) * 6168039388562555137569341322486025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK) = N3.frac (35489483333506013157318051093008937623441) (49344315108500441100554730579888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49344315108500441100554730579888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790792201759 : Int) * 49344315108500441100554730579888200000000 ≤ (35489483333506013157318051093008937623441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11466412956471012269356458002719044297216 rfl
  have hInt18 : (35489483333506013157318051093008937623441 : Int) * 1099511627776 < ((790792201759 : Int)+1) * 49344315108500441100554730579888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37877902152029428831198272577169155702783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK)) = N3.frac (790792201759) 1099511627776 := root129_rdn_cert (790792201759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082E0LogDown = N3.frac (790792201759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790792201759 : Int) * 1099511627776 = (790792201759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK)) = q11EdgeS002G014082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082E0LogUp_exact : rup (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK) = q11EdgeS002G014082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogArgument = N3.frac (35489483333506013157318051093008937623441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49344315108500441100554730579888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35489483333506013157318051093008937623441 : Int) * 1 * (49344315108500441100554730579888200000000 : Int) = (35489483333506013157318051093008937623441 : Int) * 6168039388562555137569341322486025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK) = N3.frac (35489483333506013157318051093008937623441) (49344315108500441100554730579888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49344315108500441100554730579888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790792201760 : Int)-1) * 49344315108500441100554730579888200000000 < (35489483333506013157318051093008937623441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11466412956471012269356458002719044297215 rfl
  have hInt18 : (35489483333506013157318051093008937623441 : Int) * 1099511627776 ≤ (790792201760 : Int) * 49344315108500441100554730579888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37877902152029428831198272577169155702784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK)) = N3.frac (790792201760) 1099511627776 := root129_rup_cert (790792201760 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082E0LogUp = N3.frac (24712256305) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790792201760 : Int) * 34359738368 = (24712256305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082E0LogArgument / pow2z q11EdgeS002G014082E0LogK)) = q11EdgeS002G014082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082E0LogY_exact : logCoordinate q11EdgeS002G014082E0LogDown = q11EdgeS002G014082E0LogY := by
  have hBridge1 : q11EdgeS002G014082E0LogDown = N3.frac (790792201759) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790792201759 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308719426017 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082E0LogDown - (1 : Rat)) = N3.frac (-308719426017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790792201759 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1890303829535 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082E0LogDown + (1 : Rat)) = N3.frac (1890303829535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-308719426017 : Int) * 1099511627776 * (1890303829535 : Int) = (-308719426017 : Int) * 1099511627776 * (1890303829535 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082E0LogDown - (1 : Rat)) / (q11EdgeS002G014082E0LogDown + (1 : Rat))) = N3.frac (-308719426017) (1890303829535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082E0LogDown = ((q11EdgeS002G014082E0LogDown - (1 : Rat)) / (q11EdgeS002G014082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082E0LogDown = N3.frac (-308719426017) (1890303829535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt23 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-308719426017 : Int) * 1890303829535 = (-308719426017 : Int) * 1890303829535 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082E0LogDown = q11EdgeS002G014082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082E0LogH0 : Rat := ((45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068 : Rat) / 44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125)
def q11EdgeS002G014082E0LogH1 : Rat := ((12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861 : Rat) / 37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375)
def q11EdgeS002G014082E0LogH2 : Rat := ((716273295488435177030107949678312825401907584900995705997527079567534045408 : Rat) / 3513018284172700523072549447069504355283805748695449372598196493452649578125)
def q11EdgeS002G014082E0LogH3 : Rat := ((143426406771744973901862712181221263512820423633847 : Rat) / 983144110286046683632910741163042954629743565298125)
def q11EdgeS002G014082E0LogH4 : Rat := ((40163503403503943149837076 : Rat) / 353751608227513947493306275)
def q11EdgeS002G014082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082E0LogP1 : Rat := ((95307684000265936484289 : Rat) / 3573248567954686338316225)
def q11EdgeS002G014082E0LogP2 : Rat := ((9083554629494547580817444675565675993543835521 : Rat) / 12768105328390216670557282352766791618568098250625)
def q11EdgeS002G014082E0LogP3 : Rat := ((865732554227019069138528328795033190172802614079488098680463216629569 : Rat) / 45623614080164941858085057754149407211477996736304537306470084330553890625)
def q11EdgeS002G014082E0LogP4 : Rat := ((82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441 : Rat) / 163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625)
def q11EdgeS002G014082E0LogP5 : Rat := ((7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449 : Rat) / 582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625)
def q11EdgeS002G014082E0LogP6 : Rat := ((749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761 : Rat) / 2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625)
theorem q11EdgeS002G014082E0LogH6_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 6 0 = q11EdgeS002G014082E0LogH6 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082E0LogH5_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 5 1 = q11EdgeS002G014082E0LogH5 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95307684000265936484289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3573248567954686338316225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH6)) = q11EdgeS002G014082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 5 0 q11EdgeS002G014082E0LogH6 q11EdgeS002G014082E0LogH5 q11EdgeS002G014082E0LogH6_exact hBridge32
theorem q11EdgeS002G014082E0LogH4_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 4 2 = q11EdgeS002G014082E0LogH4 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH4 = N3.frac (40163503403503943149837076) (353751608227513947493306275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39305734247501549721478475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95307684000265936484289 : Int) * (1 : Int) * (39305734247501549721478475 : Int) = (95307684000265936484289 : Int) * 3573248567954686338316225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH5) = N3.frac (95307684000265936484289) (39305734247501549721478475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39305734247501549721478475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353751608227513947493306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39305734247501549721478475 + (95307684000265936484289 : Int) * 9) * (353751608227513947493306275 : Int) = (40163503403503943149837076 : Int) * 9 * 39305734247501549721478475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH5)) = N3.frac (40163503403503943149837076) (353751608227513947493306275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353751608227513947493306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353751608227513947493306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40163503403503943149837076 : Int) * 353751608227513947493306275 = (40163503403503943149837076 : Int) * 353751608227513947493306275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH5)) = q11EdgeS002G014082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 4 1 q11EdgeS002G014082E0LogH5 q11EdgeS002G014082E0LogH4 q11EdgeS002G014082E0LogH5_exact hBridge32
theorem q11EdgeS002G014082E0LogH3_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 3 3 = q11EdgeS002G014082E0LogH3 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH3 = N3.frac (143426406771744973901862712181221263512820423633847) (983144110286046683632910741163042954629743565298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E0LogH4 = N3.frac (40163503403503943149837076) (353751608227513947493306275) := rfl
  have hInt19 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353751608227513947493306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140449158612292383376130105880434707804249080756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95307684000265936484289 : Int) * (40163503403503943149837076 : Int) * (140449158612292383376130105880434707804249080756875 : Int) = (425321165636084360818943757255222244081620410996 : Int) * 3573248567954686338316225 * 353751608227513947493306275 := rfl
  have hBridge23 : ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH4) = N3.frac (425321165636084360818943757255222244081620410996) (140449158612292383376130105880434707804249080756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140449158612292383376130105880434707804249080756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (983144110286046683632910741163042954629743565298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140449158612292383376130105880434707804249080756875 + (425321165636084360818943757255222244081620410996 : Int) * 7) * (983144110286046683632910741163042954629743565298125 : Int) = (143426406771744973901862712181221263512820423633847 : Int) * 7 * 140449158612292383376130105880434707804249080756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH4)) = N3.frac (143426406771744973901862712181221263512820423633847) (983144110286046683632910741163042954629743565298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (983144110286046683632910741163042954629743565298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983144110286046683632910741163042954629743565298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143426406771744973901862712181221263512820423633847 : Int) * 983144110286046683632910741163042954629743565298125 = (143426406771744973901862712181221263512820423633847 : Int) * 983144110286046683632910741163042954629743565298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH4)) = q11EdgeS002G014082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 3 2 q11EdgeS002G014082E0LogH4 q11EdgeS002G014082E0LogH3 q11EdgeS002G014082E0LogH4_exact hBridge32
theorem q11EdgeS002G014082E0LogH2_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 2 4 = q11EdgeS002G014082E0LogH2 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH2 = N3.frac (716273295488435177030107949678312825401907584900995705997527079567534045408) (3513018284172700523072549447069504355283805748695449372598196493452649578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E0LogH3 = N3.frac (143426406771744973901862712181221263512820423633847) (983144110286046683632910741163042954629743565298125) := rfl
  have hInt19 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (983144110286046683632910741163042954629743565298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95307684000265936484289 : Int) * (143426406771744973901862712181221263512820423633847 : Int) * (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) = (13669638653895072415598060264411954345146435161905831477887780877004129783 : Int) * 3573248567954686338316225 * 983144110286046683632910741163042954629743565298125 := rfl
  have hBridge23 : ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH3) = N3.frac (13669638653895072415598060264411954345146435161905831477887780877004129783) (3513018284172700523072549447069504355283805748695449372598196493452649578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3513018284172700523072549447069504355283805748695449372598196493452649578125 + (13669638653895072415598060264411954345146435161905831477887780877004129783 : Int) * 5) * (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) = (716273295488435177030107949678312825401907584900995705997527079567534045408 : Int) * 5 * 3513018284172700523072549447069504355283805748695449372598196493452649578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH3)) = N3.frac (716273295488435177030107949678312825401907584900995705997527079567534045408) (3513018284172700523072549447069504355283805748695449372598196493452649578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (716273295488435177030107949678312825401907584900995705997527079567534045408 : Int) * 3513018284172700523072549447069504355283805748695449372598196493452649578125 = (716273295488435177030107949678312825401907584900995705997527079567534045408 : Int) * 3513018284172700523072549447069504355283805748695449372598196493452649578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH3)) = q11EdgeS002G014082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 2 3 q11EdgeS002G014082E0LogH3 q11EdgeS002G014082E0LogH2 q11EdgeS002G014082E0LogH3_exact hBridge32
theorem q11EdgeS002G014082E0LogH1_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 1 5 = q11EdgeS002G014082E0LogH1 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH1 = N3.frac (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861) (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E0LogH2 = N3.frac (716273295488435177030107949678312825401907584900995705997527079567534045408) (3513018284172700523072549447069504355283805748695449372598196493452649578125) := rfl
  have hInt19 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3513018284172700523072549447069504355283805748695449372598196493452649578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12552887553118731486743920777633077749773444663152878065732582998685493220976926485154465269092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95307684000265936484289 : Int) * (716273295488435177030107949678312825401907584900995705997527079567534045408 : Int) * (12552887553118731486743920777633077749773444663152878065732582998685493220976926485154465269092578125 : Int) = (68266348904240888708861877449866002652991781740243791629131869259053859282255578642581117204594912 : Int) * 3573248567954686338316225 * 3513018284172700523072549447069504355283805748695449372598196493452649578125 := rfl
  have hBridge23 : ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH2) = N3.frac (68266348904240888708861877449866002652991781740243791629131869259053859282255578642581117204594912) (12552887553118731486743920777633077749773444663152878065732582998685493220976926485154465269092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12552887553118731486743920777633077749773444663152878065732582998685493220976926485154465269092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12552887553118731486743920777633077749773444663152878065732582998685493220976926485154465269092578125 + (68266348904240888708861877449866002652991781740243791629131869259053859282255578642581117204594912 : Int) * 3) * (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 : Int) = (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861 : Int) * 3 * 12552887553118731486743920777633077749773444663152878065732582998685493220976926485154465269092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH2)) = N3.frac (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861) (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861 : Int) * 37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 = (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861 : Int) * 37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH2)) = q11EdgeS002G014082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 1 4 q11EdgeS002G014082E0LogH2 q11EdgeS002G014082E0LogH1 q11EdgeS002G014082E0LogH2_exact hBridge32
theorem q11EdgeS002G014082E0LogH0_exact : hsum (q11EdgeS002G014082E0LogY ^ 2) 0 6 = q11EdgeS002G014082E0LogH0 := by
  have hBridge1 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt2 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge6 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge8 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E0LogH0 = N3.frac (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068) (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E0LogH1 = N3.frac (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861) (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375) := rfl
  have hInt19 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95307684000265936484289 : Int) * (12757686599831454152870506409982675757732420008373609440619978606462654798823693221082208620706362861 : Int) * (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) = (405301854343721139994763327059992059274857291452585903796616160915650239462156399046539294930775724307320607342355553196943 : Int) * 3573248567954686338316225 * 37658662659356194460231762332899233249320333989458634197197748996056479662930779455463395807277734375 := rfl
  have hBridge23 : ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH1) = N3.frac (405301854343721139994763327059992059274857291452585903796616160915650239462156399046539294930775724307320607342355553196943) (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 + (405301854343721139994763327059992059274857291452585903796616160915650239462156399046539294930775724307320607342355553196943 : Int) * 1) * (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) = (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068 : Int) * 1 * 44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH1)) = N3.frac (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068) (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068 : Int) * 44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 = (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068 : Int) * 44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082E0LogY ^ 2) * q11EdgeS002G014082E0LogH1)) = q11EdgeS002G014082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 0 5 q11EdgeS002G014082E0LogH1 q11EdgeS002G014082E0LogH0 q11EdgeS002G014082E0LogH1_exact hBridge32
theorem q11EdgeS002G014082E0LogP0_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082E0LogP0 := by
  have hBridge1 : q11EdgeS002G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082E0LogP1_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082E0LogP1 := by
  have hBridge1 : q11EdgeS002G014082E0LogP1 = N3.frac (95307684000265936484289) (3573248567954686338316225) := rfl
  have hBridge2 : q11EdgeS002G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt4 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge8 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge10 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95307684000265936484289 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1 * 3573248567954686338316225 := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogP0 * (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95307684000265936484289 : Int) * 3573248567954686338316225 = (95307684000265936484289 : Int) * 3573248567954686338316225 := rfl
  have hBridge19 : (q11EdgeS002G014082E0LogP0 * (q11EdgeS002G014082E0LogY ^ 2)) = q11EdgeS002G014082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 0 q11EdgeS002G014082E0LogP0 q11EdgeS002G014082E0LogP1 q11EdgeS002G014082E0LogP0_exact hBridge19
theorem q11EdgeS002G014082E0LogP2_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082E0LogP2 := by
  have hBridge1 : q11EdgeS002G014082E0LogP2 = N3.frac (9083554629494547580817444675565675993543835521) (12768105328390216670557282352766791618568098250625) := rfl
  have hBridge2 : q11EdgeS002G014082E0LogP1 = N3.frac (95307684000265936484289) (3573248567954686338316225) := rfl
  have hBridge3 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt4 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge8 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge10 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge9.trans hBridge8
  have hInt11 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12768105328390216670557282352766791618568098250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95307684000265936484289 : Int) * (95307684000265936484289 : Int) * (12768105328390216670557282352766791618568098250625 : Int) = (9083554629494547580817444675565675993543835521 : Int) * 3573248567954686338316225 * 3573248567954686338316225 := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogP1 * (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (9083554629494547580817444675565675993543835521) (12768105328390216670557282352766791618568098250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12768105328390216670557282352766791618568098250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12768105328390216670557282352766791618568098250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9083554629494547580817444675565675993543835521 : Int) * 12768105328390216670557282352766791618568098250625 = (9083554629494547580817444675565675993543835521 : Int) * 12768105328390216670557282352766791618568098250625 := rfl
  have hBridge19 : (q11EdgeS002G014082E0LogP1 * (q11EdgeS002G014082E0LogY ^ 2)) = q11EdgeS002G014082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 1 q11EdgeS002G014082E0LogP1 q11EdgeS002G014082E0LogP2 q11EdgeS002G014082E0LogP1_exact hBridge19
theorem q11EdgeS002G014082E0LogP3_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082E0LogP3 := by
  have hBridge1 : q11EdgeS002G014082E0LogP3 = N3.frac (865732554227019069138528328795033190172802614079488098680463216629569) (45623614080164941858085057754149407211477996736304537306470084330553890625) := rfl
  have hBridge2 : q11EdgeS002G014082E0LogP2 = N3.frac (9083554629494547580817444675565675993543835521) (12768105328390216670557282352766791618568098250625) := rfl
  have hBridge3 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt4 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge8 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge10 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge9.trans hBridge8
  have hInt11 : (12768105328390216670557282352766791618568098250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45623614080164941858085057754149407211477996736304537306470084330553890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9083554629494547580817444675565675993543835521 : Int) * (95307684000265936484289 : Int) * (45623614080164941858085057754149407211477996736304537306470084330553890625 : Int) = (865732554227019069138528328795033190172802614079488098680463216629569 : Int) * 12768105328390216670557282352766791618568098250625 * 3573248567954686338316225 := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogP2 * (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (865732554227019069138528328795033190172802614079488098680463216629569) (45623614080164941858085057754149407211477996736304537306470084330553890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45623614080164941858085057754149407211477996736304537306470084330553890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45623614080164941858085057754149407211477996736304537306470084330553890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (865732554227019069138528328795033190172802614079488098680463216629569 : Int) * 45623614080164941858085057754149407211477996736304537306470084330553890625 = (865732554227019069138528328795033190172802614079488098680463216629569 : Int) * 45623614080164941858085057754149407211477996736304537306470084330553890625 := rfl
  have hBridge19 : (q11EdgeS002G014082E0LogP2 * (q11EdgeS002G014082E0LogY ^ 2)) = q11EdgeS002G014082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 2 q11EdgeS002G014082E0LogP2 q11EdgeS002G014082E0LogP3 q11EdgeS002G014082E0LogP2_exact hBridge19
theorem q11EdgeS002G014082E0LogP4_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082E0LogP4 := by
  have hBridge1 : q11EdgeS002G014082E0LogP4 = N3.frac (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441) (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625) := rfl
  have hBridge2 : q11EdgeS002G014082E0LogP3 = N3.frac (865732554227019069138528328795033190172802614079488098680463216629569) (45623614080164941858085057754149407211477996736304537306470084330553890625) := rfl
  have hBridge3 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt4 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge8 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge10 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge9.trans hBridge8
  have hInt11 : (45623614080164941858085057754149407211477996736304537306470084330553890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (865732554227019069138528328795033190172802614079488098680463216629569 : Int) * (95307684000265936484289 : Int) * (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 : Int) = (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441 : Int) * 45623614080164941858085057754149407211477996736304537306470084330553890625 * 3573248567954686338316225 := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogP3 * (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441) (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441 : Int) * 163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 = (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441 : Int) * 163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 := rfl
  have hBridge19 : (q11EdgeS002G014082E0LogP3 * (q11EdgeS002G014082E0LogY ^ 2)) = q11EdgeS002G014082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 3 q11EdgeS002G014082E0LogP3 q11EdgeS002G014082E0LogP4 q11EdgeS002G014082E0LogP3_exact hBridge19
theorem q11EdgeS002G014082E0LogP5_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082E0LogP5 := by
  have hBridge1 : q11EdgeS002G014082E0LogP5 = N3.frac (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449) (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625) := rfl
  have hBridge2 : q11EdgeS002G014082E0LogP4 = N3.frac (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441) (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625) := rfl
  have hBridge3 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt4 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge8 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge10 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge9.trans hBridge8
  have hInt11 : (163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82510964707011827575234679683064385702176558707341425662372653141106406796036451779901341441 : Int) * (95307684000265936484289 : Int) * (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 : Int) = (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449 : Int) * 163024513676866642684985984125104905841213567053933481373150428554357054817882162144863185312890625 * 3573248567954686338316225 := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogP4 * (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449) (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449 : Int) * 582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 = (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449 : Int) * 582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 := rfl
  have hBridge19 : (q11EdgeS002G014082E0LogP4 * (q11EdgeS002G014082E0LogY ^ 2)) = q11EdgeS002G014082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 4 q11EdgeS002G014082E0LogP4 q11EdgeS002G014082E0LogP5 q11EdgeS002G014082E0LogP4_exact hBridge19
theorem q11EdgeS002G014082E0LogP6_exact : (q11EdgeS002G014082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082E0LogP6 := by
  have hBridge1 : q11EdgeS002G014082E0LogP6 = N3.frac (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761) (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625) := rfl
  have hBridge2 : q11EdgeS002G014082E0LogP5 = N3.frac (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449) (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625) := rfl
  have hBridge3 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hInt4 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge8 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge10 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge9.trans hBridge8
  have hInt11 : (582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7863928950852978522672429561446819198516184768994407389776682505008797255782617689171065991921169683174094521120449 : Int) * (95307684000265936484289 : Int) * (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 : Int) = (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761 : Int) * 582527110037372908042178357446866764370568537269770512686205925176646537041252146737144761283728319030622670751350087890625 * 3573248567954686338316225 := rfl
  have hBridge15 : (q11EdgeS002G014082E0LogP5 * (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761) (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761 : Int) * 2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 = (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761 : Int) * 2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 := rfl
  have hBridge19 : (q11EdgeS002G014082E0LogP5 * (q11EdgeS002G014082E0LogY ^ 2)) = q11EdgeS002G014082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0LogY ^ 2) 5 q11EdgeS002G014082E0LogP5 q11EdgeS002G014082E0LogP6 q11EdgeS002G014082E0LogP5_exact hBridge19
def q11EdgeS002G014082E0LogPositive : QI := ⟨((240498293001 : Rat) / 137438953472), ((1923986344277 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082E0LogPositive_exact : logPos q11EdgeS002G014082E0LogArgument q11EdgeS002G014082E0LogK = q11EdgeS002G014082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082E0LogArgument q11EdgeS002G014082E0LogK q11EdgeS002G014082E0LogDown q11EdgeS002G014082E0LogUp q11EdgeS002G014082E0LogY q11EdgeS002G014082E0LogH0 q11EdgeS002G014082E0LogP6 q11EdgeS002G014082E0LogPositive
    q11EdgeS002G014082E0LogDown_exact q11EdgeS002G014082E0LogUp_exact q11EdgeS002G014082E0LogY_exact q11EdgeS002G014082E0LogH0_exact q11EdgeS002G014082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0LogDown = N3.frac (790792201759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082E0LogUp = N3.frac (24712256305) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G014082E0LogY = N3.frac (-308719426017) (1890303829535) := rfl
  have hBridge7 : q11EdgeS002G014082E0LogH0 = N3.frac (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068) (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125) := rfl
  have hBridge8 : q11EdgeS002G014082E0LogP6 = N3.frac (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761) (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790792201759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790792201758 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1890303829535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890303829534 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-308719426017 : Int) * 1 < (0 : Int) * 1890303829535 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308719426016 rfl
  have hBridge16 : q11EdgeS002G014082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082E0LogY) = N3.frac (308719426017) (1890303829535) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-308719426017) (1890303829535))
  have hInt18 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-308719426017 : Int) * (45259889327221435059242496850468732915808634661224915380634472399517433591638571697806685913777856289665266255196312320775068 : Int) * (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) = (-13972607054692745724948384018490637503173716478025807122448869396462650806195574625064581253126498945790174287365684583324744177524144156 : Int) * 1890303829535 * 44854587472877713919247733523408740856533777369772329476837856238601783352176415298760146618847080565357945647853956767578125 := rfl
  have hBridge22 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0) = N3.frac (-13972607054692745724948384018490637503173716478025807122448869396462650806195574625064581253126498945790174287365684583324744177524144156) (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13972607054692745724948384018490637503173716478025807122448869396462650806195574625064581253126498945790174287365684583324744177524144156 : Int) * (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) = (-27945214109385491449896768036981275006347432956051614244897738792925301612391149250129162506252997891580348574731369166649488355048288312 : Int) * 1 * 84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) = N3.frac (-27945214109385491449896768036981275006347432956051614244897738792925301612391149250129162506252997891580348574731369166649488355048288312) (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3934694191160564857224033399545778568148977673626857214314887612021062286968452263331297338093986580538859001220783846027854347017460099950673437435433349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308719426017 : Int) * (749492855448438513115539077530675557971674968042827200215032789070847078300408712587545399924664927750930643947455009925383749264165125761 : Int) * (3934694191160564857224033399545778568148977673626857214314887612021062286968452263331297338093986580538859001220783846027854347017460099950673437435433349609375 : Int) = (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * 1890303829535 * 2081514161735824733757848811396196697886502794708975971262017407359271118543156807471455662007632637221291657399162369955344612006999607324462890625 := rfl
  have hBridge32 : ((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) = N3.frac (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937) (3934694191160564857224033399545778568148977673626857214314887612021062286968452263331297338093986580538859001220783846027854347017460099950673437435433349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1890303829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-308719426017 : Int) * (-308719426017 : Int) * (3573248567954686338316225 : Int) = (95307684000265936484289 : Int) * 1890303829535 * 1890303829535 := rfl
  have hBridge37 : (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) = N3.frac (95307684000265936484289) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082E0LogY ^ 2) = (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogY) := pow_two q11EdgeS002G014082E0LogY
  have hBridge39 : (q11EdgeS002G014082E0LogY ^ 2) = N3.frac (95307684000265936484289) (3573248567954686338316225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3573248567954686338316225 - (95307684000265936484289 : Int) * 1) * (3573248567954686338316225 : Int) = (3477940883954420401831936 : Int) * 1 * 3573248567954686338316225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2)) = N3.frac (3477940883954420401831936) (3573248567954686338316225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3934694191160564857224033399545778568148977673626857214314887612021062286968452263331297338093986580538859001220783846027854347017460099950673437435433349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3573248567954686338316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3829745827374200728171188864387018151152310967347162579255791466748857451095180175972301297995254932839261856339278323682401888511305294626913098137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3477940883954420401831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * 3573248567954686338316225 * (3829745827374200728171188864387018151152310967347162579255791466748857451095180175972301297995254932839261856339278323682401888511305294626913098137600000000000 : Int) = (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * 3934694191160564857224033399545778568148977673626857214314887612021062286968452263331297338093986580538859001220783846027854347017460099950673437435433349609375 * (3477940883954420401831936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))) = N3.frac (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937) (3829745827374200728171188864387018151152310967347162579255791466748857451095180175972301297995254932839261856339278323682401888511305294626913098137600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3829745827374200728171188864387018151152310967347162579255791466748857451095180175972301297995254932839261856339278323682401888511305294626913098137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * (1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 : Int) = (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * 1 * 3829745827374200728171188864387018151152310967347162579255791466748857451095180175972301297995254932839261856339278323682401888511305294626913098137600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2)))) = N3.frac (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937) (1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G014082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G014082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((24712256305 : Int) * 1099511627776 - (790792201759 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G014082E0LogUp - q11EdgeS002G014082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790792201759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790792201759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790792201759 : Int) = (1 : Int) * 1099511627776 * (790792201759 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082E0LogUp - q11EdgeS002G014082E0LogDown) / q11EdgeS002G014082E0LogDown) = N3.frac (1) (790792201759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (601817201444517257284043964403674280895363152011696976740195801917677599457814027652790203970682918017598291710458022292948868194633689155657772564480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27945214109385491449896768036981275006347432956051614244897738792925301612391149250129162506252997891580348574731369166649488355048288312 : Int) * 1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 - (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * 84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875) * (601817201444517257284043964403674280895363152011696976740195801917677599457814027652790203970682918017598291710458022292948868194633689155657772564480000000000 : Int) = (-198350617750050407831502621297360841607874650590971372454376353721123581516339575897817342553019356726671587342812978030007939324771278770919656163104826749017 : Int) * 84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 * 1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) = N3.frac (-198350617750050407831502621297360841607874650590971372454376353721123581516339575897817342553019356726671587342812978030007939324771278770919656163104826749017) (601817201444517257284043964403674280895363152011696976740195801917677599457814027652790203970682918017598291710458022292948868194633689155657772564480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (601817201444517257284043964403674280895363152011696976740195801917677599457814027652790203970682918017598291710458022292948868194633689155657772564480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29385605539283069203322459199398158246843903906821141442392373140511601536026075568983896678256001856328041587424708119772893954816098103303602176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-198350617750050407831502621297360841607874650590971372454376353721123581516339575897817342553019356726671587342812978030007939324771278770919656163104826749017 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 601817201444517257284043964403674280895363152011696976740195801917677599457814027652790203970682918017598291710458022292948868194633689155657772564480000000000) * (29385605539283069203322459199398158246843903906821141442392373140511601536026075568983896678256001856328041587424708119772893954816098103303602176000000000000000000000 : Int) = (51420560128475631808485140743859930216343362715351716930317909836533400883866975926243637985651633798085376809151984622132085776268566064385496869680575222388637771051 : Int) * 601817201444517257284043964403674280895363152011696976740195801917677599457814027652790203970682918017598291710458022292948868194633689155657772564480000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogK : Rat) * L2.lo)) = N3.frac (51420560128475631808485140743859930216343362715351716930317909836533400883866975926243637985651633798085376809151984622132085776268566064385496869680575222388637771051) (29385605539283069203322459199398158246843903906821141442392373140511601536026075568983896678256001856328041587424708119772893954816098103303602176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27945214109385491449896768036981275006347432956051614244897738792925301612391149250129162506252997891580348574731369166649488355048288312 : Int) * 1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 + (231383004137884288907946150418803819967266704878268431124300061616786540760883633646532938727671271536318083137034505772095509071292503731644540323937 : Int) * 84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875) * (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 : Int) = (-6942271616161338183069137389432814147061928731404130528581266895504723997502581259684167049131952833424737583199456402035518749380893557413752883612489049088981 : Int) * 84788798472193380568310164425668741408198215388159754161144362730088741764499487416154866291044718399250797516178721032155259614794921875 * 1914872913687100364085594432193509075576155483673581289627895733374428725547590087986150648997627466419630928169639161841200944255652647313456549068800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) = N3.frac (-6942271616161338183069137389432814147061928731404130528581266895504723997502581259684167049131952833424737583199456402035518749380893557413752883612489049088981) (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790792201759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6942271616161338183069137389432814147061928731404130528581266895504723997502581259684167049131952833424737583199456402035518749380893557413752883612489049088981 : Int) * 790792201759 + (1 : Int) * 21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000) * (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 : Int) = (-6942271616134702105976185227792324159390696375397533604503354386083337761023642385458333750315137386180574666028379893053838794164493889889003443817289049088981 : Int) * 21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 * 790792201759 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogUp - q11EdgeS002G014082E0LogDown) / q11EdgeS002G014082E0LogDown)) = N3.frac (-6942271616134702105976185227792324159390696375397533604503354386083337761023642385458333750315137386180574666028379893053838794164493889889003443817289049088981) (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (205699238774981484423257214395787107727907327347747990096746611983581210752182528982887276747792012994296291111972956838410257683712686723125215232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6942271616134702105976185227792324159390696375397533604503354386083337761023642385458333750315137386180574666028379893053838794164493889889003443817289049088981 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000) * (205699238774981484423257214395787107727907327347747990096746611983581210752182528982887276747792012994296291111972956838410257683712686723125215232000000000000000000000 : Int) = (359943920949300732895622521571931421757565072323368759048297938436956616485955192129863956006823258580313202726436900600903964719349678851420588957410671327110679886803 : Int) * 21063602050558104004941538754128599831337710320409394185906853067118715981023490967847657138973902130615940209866030780253210386812179120448022039756800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogUp - q11EdgeS002G014082E0LogDown) / q11EdgeS002G014082E0LogDown)) + ((q11EdgeS002G014082E0LogK : Rat) * L2.hi)) = N3.frac (359943920949300732895622521571931421757565072323368759048297938436956616485955192129863956006823258580313202726436900600903964719349678851420588957410671327110679886803) (205699238774981484423257214395787107727907327347747990096746611983581210752182528982887276747792012994296291111972956838410257683712686723125215232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29385605539283069203322459199398158246843903906821141442392373140511601536026075568983896678256001856328041587424708119772893954816098103303602176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923986344008 : Int) * 29385605539283069203322459199398158246843903906821141442392373140511601536026075568983896678256001856328041587424708119772893954816098103303602176000000000000000000000 ≤ (51420560128475631808485140743859930216343362715351716930317909836533400883866975926243637985651633798085376809151984622132085776268566064385496869680575222388637771051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27460077383904306224082190239621095343077809500265265896988164806049603189491949344513128366859954333174622733007892158598691034931026889928442528544314535521420312576 rfl
  have hInt115 : (51420560128475631808485140743859930216343362715351716930317909836533400883866975926243637985651633798085376809151984622132085776268566064385496869680575222388637771051 : Int) * 1099511627776 < ((1923986344008 : Int)+1) * 29385605539283069203322459199398158246843903906821141442392373140511601536026075568983896678256001856328041587424708119772893954816098103303602176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925528155378762979240268959777062903766094406555875545404208334461998346534126224470768311396047523153418854416815961174202919885071213375159647455685464478579687423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogK : Rat) * L2.lo))) = N3.frac (1923986344008) 1099511627776 := root129_rdn_cert (1923986344008 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (205699238774981484423257214395787107727907327347747990096746611983581210752182528982887276747792012994296291111972956838410257683712686723125215232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923986344277 : Int)-1) * 205699238774981484423257214395787107727907327347747990096746611983581210752182528982887276747792012994296291111972956838410257683712686723125215232000000000000000000000 < (359943920949300732895622521571931421757565072323368759048297938436956616485955192129863956006823258580313202726436900600903964719349678851420588957410671327110679886803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8861209925222400606394235914548265003056057533029341664139938312382214843834497115640468689518781938197606944944245238728802520569170551866756952393801252829950640127 rfl
  have hInt119 : (359943920949300732895622521571931421757565072323368759048297938436956616485955192129863956006823258580313202726436900600903964719349678851420588957410671327110679886803 : Int) * 1099511627776 ≤ (1923986344277 : Int) * 205699238774981484423257214395787107727907327347747990096746611983581210752182528982887276747792012994296291111972956838410257683712686723125215232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196838028849759083816862978481238842724851269814718648432606673671198995908348031867246808058273231056098684167028711599681455163143516171258458279606198747170049359872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogUp - q11EdgeS002G014082E0LogDown) / q11EdgeS002G014082E0LogDown)) + ((q11EdgeS002G014082E0LogK : Rat) * L2.hi))) = N3.frac (1923986344277) 1099511627776 := root129_rup_cert (1923986344277 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082E0LogPositive.lo = N3.frac (240498293001) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G014082E0LogPositive.hi = N3.frac (1923986344277) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923986344008 : Int) * 137438953472 = (240498293001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogK : Rat) * L2.lo))) = q11EdgeS002G014082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923986344277 : Int) * 1099511627776 = (1923986344277 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082E0LogY * q11EdgeS002G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E0LogY) * q11EdgeS002G014082E0LogP6) / ((1 : Rat) - (q11EdgeS002G014082E0LogY ^ 2))))) + ((q11EdgeS002G014082E0LogUp - q11EdgeS002G014082E0LogDown) / q11EdgeS002G014082E0LogDown)) + ((q11EdgeS002G014082E0LogK : Rat) * L2.hi))) = q11EdgeS002G014082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082E0LogValue : QI := ⟨((240498293001 : Rat) / 137438953472), ((1923986344277 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082E0LogValue_exact : logI q11EdgeS002G014082E0LogArgument = q11EdgeS002G014082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082E0LogArgument q11EdgeS002G014082E0LogK q11EdgeS002G014082E0LogPositive q11EdgeS002G014082E0LogValue q11EdgeS002G014082E0LogK_exact q11EdgeS002G014082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0LogArgument = N3.frac (35489483333506013157318051093008937623441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (35489483333506013157318051093008937623441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35489483333506013157318051093008937623440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082E0LogPositive.lo = N3.frac (240498293001) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G014082E0LogPositive.hi = N3.frac (1923986344277) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082E0LogValue.lo = N3.frac (240498293001) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G014082E0LogValue.hi = N3.frac (1923986344277) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (240498293001 : Int) * 137438953472 = (240498293001 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G014082E0LogPositive.lo = q11EdgeS002G014082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1923986344277 : Int) * 1099511627776 = (1923986344277 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082E0LogPositive.hi = q11EdgeS002G014082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082E0AtanMagnitude : Rat := ((187938137662291556521 : Rat) / 12989986356250000000)
def q11EdgeS002G014082E0AtanReduced : Rat := ((12989986356250000000 : Rat) / 187938137662291556521)
def q11EdgeS002G014082E0AtanRatio : Rat := ((12989986356250000000 : Rat) / 187938137662291556521)
def q11EdgeS002G014082E0AtanDown : Rat := ((75996501939 : Rat) / 1099511627776)
def q11EdgeS002G014082E0AtanUp : Rat := ((18999125485 : Rat) / 274877906944)
def q11EdgeS002G014082E0AtanIndex : Nat := 0
theorem q11EdgeS002G014082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082E0AtanArgument = q11EdgeS002G014082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082E0AtanArgument = N3.frac (187938137662291556521) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (187938137662291556521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187938137662291556521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082E0AtanMagnitude = N3.frac (187938137662291556521) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187938137662291556521 : Int) * 12989986356250000000 = (187938137662291556521 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082E0AtanArgument = q11EdgeS002G014082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082E0AtanMagnitude = q11EdgeS002G014082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G014082E0AtanMagnitude = N3.frac (187938137662291556521) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (187938137662291556521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174948151306041556520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (187938137662291556521 : Int) = (12989986356250000000 : Int) * 1 * (187938137662291556521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082E0AtanMagnitude) = N3.frac (12989986356250000000) (187938137662291556521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082E0AtanReduced = N3.frac (12989986356250000000) (187938137662291556521) := rfl
  have hInt14 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 187938137662291556521 = (12989986356250000000 : Int) * 187938137662291556521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082E0AtanMagnitude) = q11EdgeS002G014082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082E0AtanIndex_exact : atIdx q11EdgeS002G014082E0AtanReduced = q11EdgeS002G014082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G014082E0AtanReduced = N3.frac (12989986356250000000) (187938137662291556521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187938137662291556521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187938137662291556520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 187938137662291556521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84018246812291556520 rfl
  have hBridge13 : q11EdgeS002G014082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082E0AtanIndex]
theorem q11EdgeS002G014082E0AtanRatio_exact : (q11EdgeS002G014082E0AtanReduced - (q11EdgeS002G014082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082E0AtanReduced * ((q11EdgeS002G014082E0AtanIndex : Rat) / 4)) = q11EdgeS002G014082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G014082E0AtanReduced = N3.frac (12989986356250000000) (187938137662291556521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 187938137662291556521) * (187938137662291556521 : Int) = (12989986356250000000 : Int) * 187938137662291556521 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082E0AtanReduced - ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (187938137662291556521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187938137662291556521 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082E0AtanReduced * ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082E0AtanReduced * ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (187938137662291556521 : Int) = (12989986356250000000 : Int) * 187938137662291556521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082E0AtanReduced - ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082E0AtanReduced * ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (187938137662291556521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082E0AtanRatio = N3.frac (12989986356250000000) (187938137662291556521) := rfl
  have hInt35 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187938137662291556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 187938137662291556521 = (12989986356250000000 : Int) * 187938137662291556521 := rfl
  have hBridge38 : ((q11EdgeS002G014082E0AtanReduced - ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082E0AtanReduced * ((q11EdgeS002G014082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082E0AtanDown_exact : rdn q11EdgeS002G014082E0AtanRatio = q11EdgeS002G014082E0AtanDown := by
  have hBridge1 : q11EdgeS002G014082E0AtanRatio = N3.frac (12989986356250000000) (187938137662291556521) := rfl
  have hInt2 : 0 < (187938137662291556521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75996501939 : Int) * 187938137662291556521 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84079328868495405781 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((75996501939 : Int)+1) * 187938137662291556521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103858808793796150739 rfl
  have hBridge5 : (rdn q11EdgeS002G014082E0AtanRatio) = N3.frac (75996501939) 1099511627776 := root129_rdn_cert (75996501939 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75996501939 : Int) * 1099511627776 = (75996501939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082E0AtanRatio) = q11EdgeS002G014082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082E0AtanUp_exact : rup q11EdgeS002G014082E0AtanRatio = q11EdgeS002G014082E0AtanUp := by
  have hBridge1 : q11EdgeS002G014082E0AtanRatio = N3.frac (12989986356250000000) (187938137662291556521) := rfl
  have hInt2 : 0 < (187938137662291556521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75996501940 : Int)-1) * 187938137662291556521 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84079328868495405780 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (75996501940 : Int) * 187938137662291556521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103858808793796150740 rfl
  have hBridge5 : (rup q11EdgeS002G014082E0AtanRatio) = N3.frac (75996501940) 1099511627776 := root129_rup_cert (75996501940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082E0AtanUp = N3.frac (18999125485) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75996501940 : Int) * 274877906944 = (18999125485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082E0AtanRatio) = q11EdgeS002G014082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082E0AtanH0 : Rat := ((992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G014082E0AtanH1 : Rat := ((820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G014082E0AtanH2 : Rat := ((135584695156662328700274327850626725786467347576514514538607635480834753077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G014082E0AtanH3 : Rat := ((16017015649294367880270006974437844531185180319735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G014082E0AtanH4 : Rat := ((13246204800998241044930447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082E0AtanP1 : Rat := ((5775468306964430759721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082E0AtanP2 : Rat := ((33356034164750588209130400495548025235997841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082E0AtanP3 : Rat := ((192646718164539789967479969348137570830072077836522024113145762361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082E0AtanP4 : Rat := ((1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082E0AtanP5 : Rat := ((6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082E0AtanP6 : Rat := ((37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082E0AtanH6_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 6 0 = q11EdgeS002G014082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082E0AtanH5_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 5 1 = q11EdgeS002G014082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5775468306964430759721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH6)) = q11EdgeS002G014082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E0AtanDown ^ 2) 5 0 q11EdgeS002G014082E0AtanH6 q11EdgeS002G014082E0AtanH5 q11EdgeS002G014082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98373a7f33d1f8de : q11EdgeS002G014082E0AtanH4 = N3.frac (13246204800998241044930447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanH4_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 4 2 = q11EdgeS002G014082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH4 = N3.frac (13246204800998241044930447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98373a7f33d1f8de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5775468306964430759721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5775468306964430759721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH5) = N3.frac (-5775468306964430759721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5775468306964430759721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246204800998241044930447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH5)) = N3.frac (13246204800998241044930447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246204800998241044930447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246204800998241044930447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH5)) = q11EdgeS002G014082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E0AtanDown ^ 2) 4 1 q11EdgeS002G014082E0AtanH5 q11EdgeS002G014082E0AtanH4 q11EdgeS002G014082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99658ba36ee4cc29 : q11EdgeS002G014082E0AtanH3 = N3.frac (16017015649294367880270006974437844531185180319735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanH3_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 3 3 = q11EdgeS002G014082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH3 = N3.frac (16017015649294367880270006974437844531185180319735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99658ba36ee4cc29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E0AtanH4 = N3.frac (13246204800998241044930447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98373a7f33d1f8de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5775468306964430759721 : Int) * (13246204800998241044930447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8500337335080602852932312205895526432868236143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH4) = N3.frac (-8500337335080602852932312205895526432868236143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8500337335080602852932312205895526432868236143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16017015649294367880270006974437844531185180319735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH4)) = N3.frac (16017015649294367880270006974437844531185180319735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16017015649294367880270006974437844531185180319735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16017015649294367880270006974437844531185180319735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH4)) = q11EdgeS002G014082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E0AtanDown ^ 2) 3 2 q11EdgeS002G014082E0AtanH4 q11EdgeS002G014082E0AtanH3 q11EdgeS002G014082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44596b981e4b20a8 : q11EdgeS002G014082E0AtanH2 = N3.frac (135584695156662328700274327850626725786467347576514514538607635480834753077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanH2_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 2 4 = q11EdgeS002G014082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH2 = N3.frac (135584695156662328700274327850626725786467347576514514538607635480834753077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44596b981e4b20a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E0AtanH3 = N3.frac (16017015649294367880270006974437844531185180319735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99658ba36ee4cc29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5775468306964430759721 : Int) * (16017015649294367880270006974437844531185180319735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-92505766254652935527915941315599986449782496581629047351208403739393935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH3) = N3.frac (-92505766254652935527915941315599986449782496581629047351208403739393935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-92505766254652935527915941315599986449782496581629047351208403739393935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135584695156662328700274327850626725786467347576514514538607635480834753077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH3)) = N3.frac (135584695156662328700274327850626725786467347576514514538607635480834753077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135584695156662328700274327850626725786467347576514514538607635480834753077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135584695156662328700274327850626725786467347576514514538607635480834753077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH3)) = q11EdgeS002G014082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E0AtanDown ^ 2) 2 3 q11EdgeS002G014082E0AtanH3 q11EdgeS002G014082E0AtanH2 q11EdgeS002G014082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba2665457f28d9cb : q11EdgeS002G014082E0AtanH1 = N3.frac (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanH1_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 1 5 = q11EdgeS002G014082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH1 = N3.frac (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba2665457f28d9cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E0AtanH2 = N3.frac (135584695156662328700274327850626725786467347576514514538607635480834753077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44596b981e4b20a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5775468306964430759721 : Int) * (135584695156662328700274327850626725786467347576514514538607635480834753077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-783065109786737034709068592789814349526387651788274933910682273522815048491862373607310552411517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH2) = N3.frac (-783065109786737034709068592789814349526387651788274933910682273522815048491862373607310552411517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-783065109786737034709068592789814349526387651788274933910682273522815048491862373607310552411517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH2)) = N3.frac (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH2)) = q11EdgeS002G014082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E0AtanDown ^ 2) 1 4 q11EdgeS002G014082E0AtanH2 q11EdgeS002G014082E0AtanH1 q11EdgeS002G014082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f6f8a6439045b13 : q11EdgeS002G014082E0AtanH0 = N3.frac (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanH0_exact : hsum (-q11EdgeS002G014082E0AtanDown ^ 2) 0 6 = q11EdgeS002G014082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge8 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (-5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E0AtanH0 = N3.frac (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f6f8a6439045b13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E0AtanH1 = N3.frac (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba2665457f28d9cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5775468306964430759721 : Int) * (820005813500190170617956151096908121073462078151946491627878972190986149280071024638018471813347209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1578639195798978028355454409861664016900149032253491898896158193496170589075342774694729340699008072381345275761274989563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH1) = N3.frac (-1578639195798978028355454409861664016900149032253491898896158193496170589075342774694729340699008072381345275761274989563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1578639195798978028355454409861664016900149032253491898896158193496170589075342774694729340699008072381345275761274989563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH1)) = N3.frac (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082E0AtanDown ^ 2)) * q11EdgeS002G014082E0AtanH1)) = q11EdgeS002G014082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E0AtanDown ^ 2) 0 5 q11EdgeS002G014082E0AtanH1 q11EdgeS002G014082E0AtanH0 q11EdgeS002G014082E0AtanH1_exact hBridge33
theorem q11EdgeS002G014082E0AtanP0_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a13aff640cc5c207 : q11EdgeS002G014082E0AtanP1 = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanP1_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP1 = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a13aff640cc5c207
  have hBridge2 : q11EdgeS002G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge10 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5775468306964430759721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0AtanP0 * (q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5775468306964430759721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5775468306964430759721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E0AtanP0 * (q11EdgeS002G014082E0AtanDown ^ 2)) = q11EdgeS002G014082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0AtanDown ^ 2) 0 q11EdgeS002G014082E0AtanP0 q11EdgeS002G014082E0AtanP1 q11EdgeS002G014082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da6e6f122a4e06d9 : q11EdgeS002G014082E0AtanP2 = N3.frac (33356034164750588209130400495548025235997841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanP2_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP2 = N3.frac (33356034164750588209130400495548025235997841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da6e6f122a4e06d9
  have hBridge2 : q11EdgeS002G014082E0AtanP1 = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a13aff640cc5c207
  have hBridge3 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge10 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5775468306964430759721 : Int) * (5775468306964430759721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33356034164750588209130400495548025235997841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0AtanP1 * (q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (33356034164750588209130400495548025235997841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33356034164750588209130400495548025235997841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33356034164750588209130400495548025235997841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E0AtanP1 * (q11EdgeS002G014082E0AtanDown ^ 2)) = q11EdgeS002G014082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0AtanDown ^ 2) 1 q11EdgeS002G014082E0AtanP1 q11EdgeS002G014082E0AtanP2 q11EdgeS002G014082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61f794a9675dcf19 : q11EdgeS002G014082E0AtanP3 = N3.frac (192646718164539789967479969348137570830072077836522024113145762361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanP3_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP3 = N3.frac (192646718164539789967479969348137570830072077836522024113145762361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61f794a9675dcf19
  have hBridge2 : q11EdgeS002G014082E0AtanP2 = N3.frac (33356034164750588209130400495548025235997841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da6e6f122a4e06d9
  have hBridge3 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge10 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33356034164750588209130400495548025235997841 : Int) * (5775468306964430759721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (192646718164539789967479969348137570830072077836522024113145762361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0AtanP2 * (q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (192646718164539789967479969348137570830072077836522024113145762361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192646718164539789967479969348137570830072077836522024113145762361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (192646718164539789967479969348137570830072077836522024113145762361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E0AtanP2 * (q11EdgeS002G014082E0AtanDown ^ 2)) = q11EdgeS002G014082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0AtanDown ^ 2) 2 q11EdgeS002G014082E0AtanP2 q11EdgeS002G014082E0AtanP3 q11EdgeS002G014082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e1b9f36c2cf266b6 : q11EdgeS002G014082E0AtanP4 = N3.frac (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanP4_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP4 = N3.frac (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1b9f36c2cf266b6
  have hBridge2 : q11EdgeS002G014082E0AtanP3 = N3.frac (192646718164539789967479969348137570830072077836522024113145762361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61f794a9675dcf19
  have hBridge3 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge10 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192646718164539789967479969348137570830072077836522024113145762361 : Int) * (5775468306964430759721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0AtanP3 * (q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E0AtanP3 * (q11EdgeS002G014082E0AtanDown ^ 2)) = q11EdgeS002G014082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0AtanDown ^ 2) 3 q11EdgeS002G014082E0AtanP3 q11EdgeS002G014082E0AtanP4 q11EdgeS002G014082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5c13019f1f1a3ce : q11EdgeS002G014082E0AtanP5 = N3.frac (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanP5_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP5 = N3.frac (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5c13019f1f1a3ce
  have hBridge2 : q11EdgeS002G014082E0AtanP4 = N3.frac (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1b9f36c2cf266b6
  have hBridge3 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge10 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1112625015200008470790261813980690501179185507812467862157507090229953079323030956661281 : Int) * (5775468306964430759721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0AtanP4 * (q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E0AtanP4 * (q11EdgeS002G014082E0AtanDown ^ 2)) = q11EdgeS002G014082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0AtanDown ^ 2) 4 q11EdgeS002G014082E0AtanP4 q11EdgeS002G014082E0AtanP5 q11EdgeS002G014082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0edcaff2780fcc86 : q11EdgeS002G014082E0AtanP6 = N3.frac (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanP6_exact : (q11EdgeS002G014082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G014082E0AtanP6 = N3.frac (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0edcaff2780fcc86
  have hBridge2 : q11EdgeS002G014082E0AtanP5 = N3.frac (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5c13019f1f1a3ce
  have hBridge3 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75996501939 : Int) * (75996501939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5775468306964430759721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E0AtanDown ^ 2) = (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanDown) := pow_two q11EdgeS002G014082E0AtanDown
  have hBridge10 : (q11EdgeS002G014082E0AtanDown ^ 2) = N3.frac (5775468306964430759721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6425930512823466962674617222337433324061534446541833655185830540689837530691186970935782114765226660495062601 : Int) * (5775468306964430759721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E0AtanP5 * (q11EdgeS002G014082E0AtanDown ^ 2)) = N3.frac (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E0AtanP5 * (q11EdgeS002G014082E0AtanDown ^ 2)) = q11EdgeS002G014082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E0AtanDown ^ 2) 5 q11EdgeS002G014082E0AtanP5 q11EdgeS002G014082E0AtanP6 q11EdgeS002G014082E0AtanP5_exact hBridge19
def q11EdgeS002G014082E0AtanSeries : QI := ⟨((1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Rat) / (5005 * 2 ^ 520)), ((1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G014082E0AtanShifted : QI := ⟨((1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Rat) / (5005 * 2 ^ 520)), ((1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G014082E0AtanPositive : QI := ⟨((492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G014082E0AtanValue : QI := ⟨((1651232999289 : Rat) / 1099511627776), ((1651232999291 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e2bcb68cb01b8977 : q11EdgeS002G014082E0AtanSeries.lo = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0f9c67d84ec04a3 : q11EdgeS002G014082E0AtanSeries.hi = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanSeries_exact : atser q11EdgeS002G014082E0AtanRatio = q11EdgeS002G014082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082E0AtanRatio q11EdgeS002G014082E0AtanDown q11EdgeS002G014082E0AtanUp q11EdgeS002G014082E0AtanH0 q11EdgeS002G014082E0AtanP6 q11EdgeS002G014082E0AtanSeries
    q11EdgeS002G014082E0AtanDown_exact q11EdgeS002G014082E0AtanUp_exact q11EdgeS002G014082E0AtanH0_exact q11EdgeS002G014082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0AtanDown = N3.frac (75996501939) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082E0AtanUp = N3.frac (18999125485) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G014082E0AtanH0 = N3.frac (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f6f8a6439045b13
  have hBridge7 : q11EdgeS002G014082E0AtanP6 = N3.frac (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0edcaff2780fcc86
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (75996501939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75996501939 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (75996501939 : Int) * (992587563867660828989173426811297907600036581206997560540907694074653163887408517157718731672154057030441375933746509960197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (75433182722095972529670065740672076022032822880168521070015361461564397980121926151861686360339476507420654608174794579724594123321983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanH0) = N3.frac (75433182722095972529670065740672076022032822880168521070015361461564397980121926151861686360339476507420654608174794579724594123321983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75996501939 : Int) * (37112758019567625062362028133861026838367380981871459634281248721320276934588116837308312869767074299841807881295440868251884294321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) = N3.frac (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) / (13 : Rat)) = N3.frac (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((75433182722095972529670065740672076022032822880168521070015361461564397980121926151861686360339476507420654608174794579724594123321983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanH0) - ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) / (13 : Rat))) = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((75433182722095972529670065740672076022032822880168521070015361461564397980121926151861686360339476507420654608174794579724594123321983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2820439786795708817993420866994942077678517708383146105945415149321157696699442797392859746548072116506285020044134453775964168313769523188419 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1185510589229850537645991725702887162412550035093502680633547018690570191154958522914220034112344162300499250277031619809645547450096928851177915651786294212419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanH0) + ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) / (13 : Rat))) = N3.frac (1185510589229850537645991725702887162412550035093502680633547018690570191154958522914220034112344162300499250277031619809645547450096928851177915651786294212419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18999125485 : Int) * 1099511627776 - (75996501939 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082E0AtanUp - q11EdgeS002G014082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1185510589229850537645991725702887162412550035093502680633547018690570191154958522914220034112344162300499250277031619809645547450096928851177915651786294212419 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanH0) + ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G014082E0AtanUp - q11EdgeS002G014082E0AtanDown)) = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082E0AtanSeries.lo = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bcb68cb01b8977
  have hBridge52 : q11EdgeS002G014082E0AtanSeries.hi = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0f9c67d84ec04a3
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanH0) - ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) / (13 : Rat))) = q11EdgeS002G014082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanH0) + ((q11EdgeS002G014082E0AtanDown * q11EdgeS002G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G014082E0AtanUp - q11EdgeS002G014082E0AtanDown)) = q11EdgeS002G014082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d12660f4845c3e4 : q11EdgeS002G014082E0AtanShifted.lo = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_634d6c8ac106d83c : q11EdgeS002G014082E0AtanShifted.hi = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanShifted_exact : atanS q11EdgeS002G014082E0AtanReduced = q11EdgeS002G014082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082E0AtanReduced q11EdgeS002G014082E0AtanRatio q11EdgeS002G014082E0AtanIndex q11EdgeS002G014082E0AtanSeries q11EdgeS002G014082E0AtanShifted
    q11EdgeS002G014082E0AtanIndex_exact q11EdgeS002G014082E0AtanRatio_exact q11EdgeS002G014082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0AtanSeries.lo = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bcb68cb01b8977
  have hBridge5 : q11EdgeS002G014082E0AtanSeries.hi = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0f9c67d84ec04a3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082E0AtanSeries.lo) = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082E0AtanSeries.hi) = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082E0AtanShifted.lo = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d12660f4845c3e4
  have hBridge17 : q11EdgeS002G014082E0AtanShifted.hi = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_634d6c8ac106d83c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082E0AtanSeries.lo) = q11EdgeS002G014082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082E0AtanSeries.hi) = q11EdgeS002G014082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_59fc325f07700a16 : q11EdgeS002G014082E0AtanPositive.lo = N3.frac (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d424518a75fab3fb : q11EdgeS002G014082E0AtanPositive.hi = N3.frac (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E0AtanPositive_exact : atanP q11EdgeS002G014082E0AtanMagnitude = q11EdgeS002G014082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082E0AtanMagnitude q11EdgeS002G014082E0AtanReduced q11EdgeS002G014082E0AtanShifted q11EdgeS002G014082E0AtanPositive
    q11EdgeS002G014082E0AtanReduced_exact q11EdgeS002G014082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0AtanMagnitude = N3.frac (187938137662291556521) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (187938137662291556521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174948151306041556520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082E0AtanShifted.lo = N3.frac (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d12660f4845c3e4
  have hBridge24 : q11EdgeS002G014082E0AtanShifted.hi = N3.frac (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_634d6c8ac106d83c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1185510589245474889140323266820952056547664832453774414337585199300620271737883508467012961041046294346332027592686553599908187597688645969452753519744276543299 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082E0AtanShifted.hi) = N3.frac (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1185510589229848365907355893007097307478482448988102868174911563668068613185293545622793575541390169798494408261501909970180113466567521358768314049253439129789 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082E0AtanShifted.lo) = N3.frac (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082E0AtanPositive.lo = N3.frac (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59fc325f07700a16
  have hBridge46 : q11EdgeS002G014082E0AtanPositive.hi = N3.frac (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d424518a75fab3fb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082E0AtanShifted.hi) = q11EdgeS002G014082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082E0AtanShifted.lo) = q11EdgeS002G014082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082E0AtanValue_exact : atanI q11EdgeS002G014082E0AtanArgument = q11EdgeS002G014082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082E0AtanArgument q11EdgeS002G014082E0AtanMagnitude q11EdgeS002G014082E0AtanPositive q11EdgeS002G014082E0AtanValue
    q11EdgeS002G014082E0AtanMagnitude_exact q11EdgeS002G014082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0AtanArgument = N3.frac (187938137662291556521) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (187938137662291556521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187938137662291556521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082E0AtanPositive.lo = N3.frac (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59fc325f07700a16
  have hBridge10 : q11EdgeS002G014082E0AtanPositive.hi = N3.frac (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d424518a75fab3fb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1651232999289 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86003698682231249261815844769000891185595019902078160460208858593580782561252500208347779739565666619276966038989055934454627722476539706108130800388438008901416527748661248 rfl
  have hInt13 : (492085357283301176041858346977101033560018297684840877309585413648870424917057515514488430558912815826432859943476929306123164303927617821186738896655576383404832271852593673 : Int) * 1099511627776 < ((1651232999289 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241662701168172551926504443883441783951290848906832624967068607352842210458855422735467556502257339511526791042179707173568019657766588138530054811308099591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G014082E0AtanPositive.lo) = N3.frac (1651232999289) 1099511627776 := root129_rdn_cert (1651232999289 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1651232999291 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86049245143832470693322534993237573024176431166027504341788570909511778401728071959144595850954141760796485734363526646383033945026937634277869418344145087319828135344603135 rfl
  have hInt17 : (492085357283599228320736809855065797261035551888907677976275428389348840739804520726838865712529135404604039654531942843508751886084886895567116253095878124417688422079045111 : Int) * 1099511627776 ≤ (1651232999291 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241617154706571330494997753659205102112709437642883281085488895036911214618379850984670740390868864370007271346805236461639613435216190210360316193352392512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G014082E0AtanPositive.hi) = N3.frac (1651232999291) 1099511627776 := root129_rup_cert (1651232999291 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082E0AtanValue.lo = N3.frac (1651232999289) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082E0AtanValue.hi = N3.frac (1651232999291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651232999289 : Int) * 1099511627776 = (1651232999289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082E0AtanPositive.lo) = q11EdgeS002G014082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651232999291 : Int) * 1099511627776 = (1651232999291 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082E0AtanPositive.hi) = q11EdgeS002G014082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082E0 : EV := ⟨⟨((-55966943171 : Rat) / 1099511627776), ((-437241741 : Rat) / 8589934592)⟩, ⟨((240498293001 : Rat) / 274877906944), ((1923986344277 : Rat) / 2199023255552)⟩, ⟨((1651232999289 : Rat) / 1099511627776), ((1651232999291 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082E0AtU_exact : edge q11EdgeS002G014082E0U q11EdgeS002G014082Y = q11EdgeS002G014082E0 := by
  refine q11Edge082_exact q11EdgeS002G014082E0U q11EdgeS002G014082Y q11EdgeS002G014082E0LogArgument q11EdgeS002G014082E0AtanArgument q11EdgeS002G014082E0LogValue q11EdgeS002G014082E0AtanValue q11EdgeS002G014082E0
    q11EdgeS002G014082E0LogArgument_exact q11EdgeS002G014082E0AtanArgument_exact q11EdgeS002G014082E0LogValue_exact q11EdgeS002G014082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E0U = N3.frac (187938137662291556521) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (187938137662291556521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187938137662291556521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082E0LogValue.lo = N3.frac (240498293001) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G014082E0LogValue.hi = N3.frac (1923986344277) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (240498293001 : Int) * (274877906944 : Int) = (240498293001 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) = N3.frac (240498293001) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1923986344277 : Int) * (2199023255552 : Int) = (1923986344277 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) = N3.frac (1923986344277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082E0AtanValue.lo = N3.frac (1651232999289) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082E0AtanValue.hi = N3.frac (1651232999291) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((240498293001 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34379613943 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) - (1 : Rat)) = N3.frac (-34379613943) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21588049462076962908279930880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187938137662291556521 : Int) * (-34379613943 : Int) * (21588049462076962908279930880000 : Int) = (-6461240617995972221900544172303 : Int) * 78536866429483645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) - (1 : Rat))) = N3.frac (-6461240617995972221900544172303) (21588049462076962908279930880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1651232999289 : Int) * (1079402473103848145413996544 : Int) = (268118676646923449383828125 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.lo) = N3.frac (268118676646923449383828125) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21588049462076962908279930880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21588049462076962908279930880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6461240617995972221900544172303 : Int) * 1079402473103848145413996544 + (268118676646923449383828125 : Int) * 21588049462076962908279930880000) * (21588049462076962908279930880000 : Int) = (-1098867085057503234223981672303 : Int) * 21588049462076962908279930880000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.lo)) = N3.frac (-1098867085057503234223981672303) (21588049462076962908279930880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1923986344277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-275036911275 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) - (1 : Rat)) = N3.frac (-275036911275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187938137662291556521 : Int) * (-275036911275 : Int) * (6908175827864628130649577881600 : Int) = (-2067596995736496749761916986971 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2067596995736496749761916986971) (6908175827864628130649577881600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1651232999291 : Int) * (1079402473103848145413996544 : Int) = (268118676647248199042734375 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.hi) = N3.frac (268118676647248199042734375) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2067596995736496749761916986971 : Int) * 1079402473103848145413996544 + (268118676647248199042734375 : Int) * 6908175827864628130649577881600) * (6908175827864628130649577881600 : Int) = (-351637465194108275888416986971 : Int) * 6908175827864628130649577881600 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.hi)) = N3.frac (-351637465194108275888416986971) (6908175827864628130649577881600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21588049462076962908279930880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-55966943171 : Int) * 21588049462076962908279930880000 ≤ (-1098867085057503234223981672303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15754875091983096230905875791872 rfl
  have hInt80 : (-1098867085057503234223981672303 : Int) * 1099511627776 < ((-55966943171 : Int)+1) * 21588049462076962908279930880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5833174370093866677374055088127 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.lo))) = N3.frac (-55966943171) 1099511627776 := root129_rdn_cert (-55966943171 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6908175827864628130649577881600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-55966942848 : Int)-1) * 6908175827864628130649577881600 < (-351637465194108275888416986971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6342370069836376657148094971903 rfl
  have hInt84 : (-351637465194108275888416986971 : Int) * 1099511627776 ≤ (-55966942848 : Int) * 6908175827864628130649577881600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565805758028251473501482909696 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.hi))) = N3.frac (-55966942848) 1099511627776 := root129_rup_cert (-55966942848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082E0.g.lo = N3.frac (-55966943171) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-55966943171 : Int) * 1099511627776 = (-55966943171 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.lo))) = q11EdgeS002G014082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082E0.g.hi = N3.frac (-437241741) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-55966942848 : Int) * 8589934592 = (-437241741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E0AtanValue.hi))) = q11EdgeS002G014082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082E0.l.lo = N3.frac (240498293001) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (240498293001 : Int) * 274877906944 = (240498293001 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.lo) = q11EdgeS002G014082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082E0.l.hi = N3.frac (1923986344277) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1923986344277 : Int) * 2199023255552 = (1923986344277 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E0LogValue.hi) = q11EdgeS002G014082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082E0.a.lo = N3.frac (1651232999289) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1651232999289 : Int) * 1099511627776 = (1651232999289 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082E0AtanValue.lo = q11EdgeS002G014082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082E0.a.hi = N3.frac (1651232999291) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1651232999291 : Int) * 1099511627776 = (1651232999291 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082E0AtanValue.hi = q11EdgeS002G014082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082E0_exact : edge (q11EdgeS002G014082X) q11EdgeS002G014082Y = q11EdgeS002G014082E0 := by
  rw [q11EdgeS002G014082E0U_exact]
  exact q11EdgeS002G014082E0AtU_exact

end Li2Lean.P0.Q11Data
end
