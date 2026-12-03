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
def q11EdgeS002G014082P02U : Rat := ((148669704447549734021 : Rat) / 78536866429483645000)
def q11EdgeS002G014082P02LogArgument : Rat := ((22271420766057350316576426490267844828441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082P02AtanArgument : Rat := ((148669704447549734021 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082P02U_exact : q11EdgeS002G014082X - pinnedEdge 2 = q11EdgeS002G014082P02U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (16 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (148669704447549734021 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 2) = N3.frac (148669704447549734021) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P02U = N3.frac (148669704447549734021) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148669704447549734021 : Int) * 78536866429483645000 = (148669704447549734021 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 2) = q11EdgeS002G014082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P02LogArgument_exact : q11EdgeS002G014082P02U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P02LogArgument := by
  have hBridge1 : q11EdgeS002G014082P02U = N3.frac (148669704447549734021) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148669704447549734021 : Int) * (148669704447549734021 : Int) * (6168039388562555137569341322486025000000 : Int) = (22102681020521789164662363990267844828441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082P02U * q11EdgeS002G014082P02U) = N3.frac (22102681020521789164662363990267844828441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02U ^ 2) = (q11EdgeS002G014082P02U * q11EdgeS002G014082P02U) := pow_two q11EdgeS002G014082P02U
  have hBridge8 : (q11EdgeS002G014082P02U ^ 2) = N3.frac (22102681020521789164662363990267844828441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22102681020521789164662363990267844828441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (22271420766057350316576426490267844828441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P02U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (22271420766057350316576426490267844828441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P02LogArgument = N3.frac (22271420766057350316576426490267844828441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22271420766057350316576426490267844828441 : Int) * 6168039388562555137569341322486025000000 = (22271420766057350316576426490267844828441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P02U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P02AtanArgument_exact : q11EdgeS002G014082P02U / q11EdgeS002G014082Y = q11EdgeS002G014082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P02U = N3.frac (148669704447549734021) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148669704447549734021 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (148669704447549734021 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P02U / q11EdgeS002G014082Y) = N3.frac (148669704447549734021) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P02AtanArgument = N3.frac (148669704447549734021) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148669704447549734021 : Int) * 12989986356250000000 = (148669704447549734021 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P02U / q11EdgeS002G014082Y) = q11EdgeS002G014082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P02LogK : Int := 2
def q11EdgeS002G014082P02LogDown : Rat := ((992523091891 : Rat) / 1099511627776)
def q11EdgeS002G014082P02LogUp : Rat := ((248130772973 : Rat) / 274877906944)
def q11EdgeS002G014082P02LogY : Rat := ((-106988535885 : Rat) / 2092034719667)
theorem q11EdgeS002G014082P02LogK_exact : logRed q11EdgeS002G014082P02LogArgument = q11EdgeS002G014082P02LogK := by
  have hBridge1 : q11EdgeS002G014082P02LogArgument = N3.frac (22271420766057350316576426490267844828441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1550140238814982765705336397945452981161 : Int) * 22271420766057350316576426490267844828441 + (-5597212230690827575670915931173920024322 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P02LogArgument.num = (22271420766057350316576426490267844828441 : Int) ∧ q11EdgeS002G014082P02LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (1550140238814982765705336397945452981161) (-5597212230690827575670915931173920024322) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22271420766057350316576426490267844828441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22271420766057350316576426490267844828441 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22271420766057350316576426490267844828441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (22271420766057350316576426490267844828441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (22271420766057350316576426490267844828441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P02LogArgument / pow2z (2 : Int)) = N3.frac (22271420766057350316576426490267844828441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24672157554250220550277365289944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24672157554250220550277365289944099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22271420766057350316576426490267844828441 : Int) * 3 ≤ (4 : Int) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31874367918828831251380181688972865514677 rfl
  have hBridge42 : (q11EdgeS002G014082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24672157554250220550277365289944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24672157554250220550277365289944099999999 rfl
  have hInt45 : (2 : Int) * 24672157554250220550277365289944100000000 ≤ (22271420766057350316576426490267844828441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17469947189671609849174548890915334485323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22271420766057350316576426490267844828441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G014082P02LogDown_exact : rdn (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK) = q11EdgeS002G014082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogArgument = N3.frac (22271420766057350316576426490267844828441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22271420766057350316576426490267844828441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (22271420766057350316576426490267844828441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK) = N3.frac (22271420766057350316576426490267844828441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24672157554250220550277365289944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992523091891 : Int) * 24672157554250220550277365289944100000000 ≤ (22271420766057350316576426490267844828441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5604667518457590615042866997254270377216 rfl
  have hInt18 : (22271420766057350316576426490267844828441 : Int) * 1099511627776 < ((992523091891 : Int)+1) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19067490035792629935234498292689829622783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK)) = N3.frac (992523091891) 1099511627776 := root129_rdn_cert (992523091891 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P02LogDown = N3.frac (992523091891) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992523091891 : Int) * 1099511627776 = (992523091891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK)) = q11EdgeS002G014082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P02LogUp_exact : rup (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK) = q11EdgeS002G014082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogArgument = N3.frac (22271420766057350316576426490267844828441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22271420766057350316576426490267844828441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (22271420766057350316576426490267844828441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK) = N3.frac (22271420766057350316576426490267844828441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24672157554250220550277365289944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992523091892 : Int)-1) * 24672157554250220550277365289944100000000 < (22271420766057350316576426490267844828441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5604667518457590615042866997254270377215 rfl
  have hInt18 : (22271420766057350316576426490267844828441 : Int) * 1099511627776 ≤ (992523091892 : Int) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19067490035792629935234498292689829622784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK)) = N3.frac (992523091892) 1099511627776 := root129_rup_cert (992523091892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P02LogUp = N3.frac (248130772973) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992523091892 : Int) * 274877906944 = (248130772973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P02LogArgument / pow2z q11EdgeS002G014082P02LogK)) = q11EdgeS002G014082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P02LogY_exact : logCoordinate q11EdgeS002G014082P02LogDown = q11EdgeS002G014082P02LogY := by
  have hBridge1 : q11EdgeS002G014082P02LogDown = N3.frac (992523091891) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((992523091891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-106988535885 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P02LogDown - (1 : Rat)) = N3.frac (-106988535885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((992523091891 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2092034719667 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P02LogDown + (1 : Rat)) = N3.frac (2092034719667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-106988535885 : Int) * 1099511627776 * (2092034719667 : Int) = (-106988535885 : Int) * 1099511627776 * (2092034719667 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P02LogDown - (1 : Rat)) / (q11EdgeS002G014082P02LogDown + (1 : Rat))) = N3.frac (-106988535885) (2092034719667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P02LogDown = ((q11EdgeS002G014082P02LogDown - (1 : Rat)) / (q11EdgeS002G014082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P02LogDown = N3.frac (-106988535885) (2092034719667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt23 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-106988535885 : Int) * 2092034719667 = (-106988535885 : Int) * 2092034719667 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P02LogDown = q11EdgeS002G014082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P02LogH0 : Rat := ((1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524 : Rat) / 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449)
def q11EdgeS002G014082P02LogH1 : Rat := ((367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681 : Rat) / 1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123)
def q11EdgeS002G014082P02LogH2 : Rat := ((83989605737748746460014369102517312384789865874464335019903195714734763744 : Rat) / 419163377861392653320577708557251753975799201881861147014134029785293826845)
def q11EdgeS002G014082P02LogH3 : Rat := ((19193756448076002766010155927920666829270490840021 : Rat) / 134082960811107279276549688854465243607257144672247)
def q11EdgeS002G014082P02LogH4 : Rat := ((4385974624773759948827164 : Rat) / 39389483414629649489318001)
def q11EdgeS002G014082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P02LogP1 : Rat := ((11446546810815932733225 : Rat) / 4376609268292183276590889)
def q11EdgeS002G014082P02LogP2 : Rat := ((131023433892200400550008155749648019018900625 : Rat) / 19154708687301039896649955550637891943893877810321)
def q11EdgeS002G014082P02LogP3 : Rat := ((1499765869360918687328606273500324638540468085790554619890910765625 : Rat) / 83832675572278530664115541711450350795159840376372229402826805957058765369)
def q11EdgeS002G014082P02LogP4 : Rat := ((17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625 : Rat) / 366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041)
def q11EdgeS002G014082P02LogP5 : Rat := ((196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625 : Rat) / 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449)
def q11EdgeS002G014082P02LogP6 : Rat := ((2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625 : Rat) / 7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161)
theorem q11EdgeS002G014082P02LogH6_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 6 0 = q11EdgeS002G014082P02LogH6 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P02LogH5_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 5 1 = q11EdgeS002G014082P02LogH5 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11446546810815932733225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4376609268292183276590889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH6)) = q11EdgeS002G014082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 5 0 q11EdgeS002G014082P02LogH6 q11EdgeS002G014082P02LogH5 q11EdgeS002G014082P02LogH6_exact hBridge32
theorem q11EdgeS002G014082P02LogH4_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 4 2 = q11EdgeS002G014082P02LogH4 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH4 = N3.frac (4385974624773759948827164) (39389483414629649489318001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11446546810815932733225 : Int) * (1 : Int) * (4376609268292183276590889 : Int) = (1040595164619630248475 : Int) * 4376609268292183276590889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH5) = N3.frac (1040595164619630248475) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39389483414629649489318001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4376609268292183276590889 + (1040595164619630248475 : Int) * 9) * (39389483414629649489318001 : Int) = (4385974624773759948827164 : Int) * 9 * 4376609268292183276590889 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH5)) = N3.frac (4385974624773759948827164) (39389483414629649489318001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39389483414629649489318001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39389483414629649489318001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4385974624773759948827164 : Int) * 39389483414629649489318001 = (4385974624773759948827164 : Int) * 39389483414629649489318001 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH5)) = q11EdgeS002G014082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 4 1 q11EdgeS002G014082P02LogH5 q11EdgeS002G014082P02LogH4 q11EdgeS002G014082P02LogH5_exact hBridge32
theorem q11EdgeS002G014082P02LogH3_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 3 3 = q11EdgeS002G014082P02LogH3 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH3 = N3.frac (19193756448076002766010155927920666829270490840021) (134082960811107279276549688854465243607257144672247) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P02LogH4 = N3.frac (4385974624773759948827164) (39389483414629649489318001) := rfl
  have hInt19 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39389483414629649489318001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19154708687301039896649955550637891943893877810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11446546810815932733225 : Int) * (4385974624773759948827164 : Int) * (19154708687301039896649955550637891943893877810321 : Int) = (5578251539280409908600053897539269339516147100 : Int) * 4376609268292183276590889 * 39389483414629649489318001 := rfl
  have hBridge23 : ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH4) = N3.frac (5578251539280409908600053897539269339516147100) (19154708687301039896649955550637891943893877810321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19154708687301039896649955550637891943893877810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134082960811107279276549688854465243607257144672247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19154708687301039896649955550637891943893877810321 + (5578251539280409908600053897539269339516147100 : Int) * 7) * (134082960811107279276549688854465243607257144672247 : Int) = (19193756448076002766010155927920666829270490840021 : Int) * 7 * 19154708687301039896649955550637891943893877810321 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH4)) = N3.frac (19193756448076002766010155927920666829270490840021) (134082960811107279276549688854465243607257144672247) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134082960811107279276549688854465243607257144672247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134082960811107279276549688854465243607257144672247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19193756448076002766010155927920666829270490840021 : Int) * 134082960811107279276549688854465243607257144672247 = (19193756448076002766010155927920666829270490840021 : Int) * 134082960811107279276549688854465243607257144672247 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH4)) = q11EdgeS002G014082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 3 2 q11EdgeS002G014082P02LogH4 q11EdgeS002G014082P02LogH3 q11EdgeS002G014082P02LogH4_exact hBridge32
theorem q11EdgeS002G014082P02LogH2_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 2 4 = q11EdgeS002G014082P02LogH2 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH2 = N3.frac (83989605737748746460014369102517312384789865874464335019903195714734763744) (419163377861392653320577708557251753975799201881861147014134029785293826845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P02LogH3 = N3.frac (19193756448076002766010155927920666829270490840021) (134082960811107279276549688854465243607257144672247) := rfl
  have hInt19 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134082960811107279276549688854465243607257144672247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11446546810815932733225 : Int) * (19193756448076002766010155927920666829270490840021 : Int) * (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) = (31386033094043159179765478213392317926005099618421123415277951535199675 : Int) * 4376609268292183276590889 * 134082960811107279276549688854465243607257144672247 := rfl
  have hBridge23 : ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH3) = N3.frac (31386033094043159179765478213392317926005099618421123415277951535199675) (83832675572278530664115541711450350795159840376372229402826805957058765369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (419163377861392653320577708557251753975799201881861147014134029785293826845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83832675572278530664115541711450350795159840376372229402826805957058765369 + (31386033094043159179765478213392317926005099618421123415277951535199675 : Int) * 5) * (419163377861392653320577708557251753975799201881861147014134029785293826845 : Int) = (83989605737748746460014369102517312384789865874464335019903195714734763744 : Int) * 5 * 83832675572278530664115541711450350795159840376372229402826805957058765369 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH3)) = N3.frac (83989605737748746460014369102517312384789865874464335019903195714734763744) (419163377861392653320577708557251753975799201881861147014134029785293826845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419163377861392653320577708557251753975799201881861147014134029785293826845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (419163377861392653320577708557251753975799201881861147014134029785293826845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83989605737748746460014369102517312384789865874464335019903195714734763744 : Int) * 419163377861392653320577708557251753975799201881861147014134029785293826845 = (83989605737748746460014369102517312384789865874464335019903195714734763744 : Int) * 419163377861392653320577708557251753975799201881861147014134029785293826845 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH3)) = q11EdgeS002G014082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 2 3 q11EdgeS002G014082P02LogH3 q11EdgeS002G014082P02LogH2 q11EdgeS002G014082P02LogH3_exact hBridge32
theorem q11EdgeS002G014082P02LogH1_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 1 5 = q11EdgeS002G014082P02LogH1 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH1 = N3.frac (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681) (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P02LogH2 = N3.frac (83989605737748746460014369102517312384789865874464335019903195714734763744) (419163377861392653320577708557251753975799201881861147014134029785293826845) := rfl
  have hInt19 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419163377861392653320577708557251753975799201881861147014134029785293826845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11446546810815932733225 : Int) * (83989605737748746460014369102517312384789865874464335019903195714734763744 : Int) * (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) = (192278190739823095789093549292403834480496174533536066532215410204574915836884499965513310838880 : Int) * 4376609268292183276590889 * 419163377861392653320577708557251753975799201881861147014134029785293826845 := rfl
  have hBridge23 : ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH2) = N3.frac (192278190739823095789093549292403834480496174533536066532215410204574915836884499965513310838880) (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 + (192278190739823095789093549292403834480496174533536066532215410204574915836884499965513310838880 : Int) * 3) * (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 : Int) = (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681 : Int) * 3 * 366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH2)) = N3.frac (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681) (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681 : Int) * 1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 = (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681 : Int) * 1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH2)) = q11EdgeS002G014082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 1 4 q11EdgeS002G014082P02LogH2 q11EdgeS002G014082P02LogH1 q11EdgeS002G014082P02LogH2_exact hBridge32
theorem q11EdgeS002G014082P02LogH0_exact : hsum (q11EdgeS002G014082P02LogY ^ 2) 0 6 = q11EdgeS002G014082P02LogH0 := by
  have hBridge1 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt2 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge6 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge8 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P02LogH0 = N3.frac (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P02LogH1 = N3.frac (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681) (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123) := rfl
  have hInt19 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11446546810815932733225 : Int) * (367479699467585396303446877235187221840743993989248109057637264483610397366870167327086805586639681 : Int) * (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) = (1402124527326762344017031391439286711981675944495133259905126705599352581177768187747203473257247883009702908153857367075 : Int) * 4376609268292183276590889 * 1100708594686097781048238789761930031011907516396942502574121854758990017858078541481570796962369123 := rfl
  have hBridge23 : ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH1) = N3.frac (1402124527326762344017031391439286711981675944495133259905126705599352581177768187747203473257247883009702908153857367075) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 + (1402124527326762344017031391439286711981675944495133259905126705599352581177768187747203473257247883009702908153857367075 : Int) * 1) * (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) = (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524 : Int) * 1 * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH1)) = N3.frac (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524 : Int) * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 = (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524 : Int) * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P02LogY ^ 2) * q11EdgeS002G014082P02LogH1)) = q11EdgeS002G014082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 0 5 q11EdgeS002G014082P02LogH1 q11EdgeS002G014082P02LogH0 q11EdgeS002G014082P02LogH1_exact hBridge32
theorem q11EdgeS002G014082P02LogP0_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P02LogP0 := by
  have hBridge1 : q11EdgeS002G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P02LogP1_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P02LogP1 := by
  have hBridge1 : q11EdgeS002G014082P02LogP1 = N3.frac (11446546810815932733225) (4376609268292183276590889) := rfl
  have hBridge2 : q11EdgeS002G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt4 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge8 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge10 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11446546810815932733225 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 1 * 4376609268292183276590889 := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogP0 * (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11446546810815932733225 : Int) * 4376609268292183276590889 = (11446546810815932733225 : Int) * 4376609268292183276590889 := rfl
  have hBridge19 : (q11EdgeS002G014082P02LogP0 * (q11EdgeS002G014082P02LogY ^ 2)) = q11EdgeS002G014082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 0 q11EdgeS002G014082P02LogP0 q11EdgeS002G014082P02LogP1 q11EdgeS002G014082P02LogP0_exact hBridge19
theorem q11EdgeS002G014082P02LogP2_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P02LogP2 := by
  have hBridge1 : q11EdgeS002G014082P02LogP2 = N3.frac (131023433892200400550008155749648019018900625) (19154708687301039896649955550637891943893877810321) := rfl
  have hBridge2 : q11EdgeS002G014082P02LogP1 = N3.frac (11446546810815932733225) (4376609268292183276590889) := rfl
  have hBridge3 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt4 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge8 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge10 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge9.trans hBridge8
  have hInt11 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19154708687301039896649955550637891943893877810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11446546810815932733225 : Int) * (11446546810815932733225 : Int) * (19154708687301039896649955550637891943893877810321 : Int) = (131023433892200400550008155749648019018900625 : Int) * 4376609268292183276590889 * 4376609268292183276590889 := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogP1 * (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (131023433892200400550008155749648019018900625) (19154708687301039896649955550637891943893877810321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19154708687301039896649955550637891943893877810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19154708687301039896649955550637891943893877810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131023433892200400550008155749648019018900625 : Int) * 19154708687301039896649955550637891943893877810321 = (131023433892200400550008155749648019018900625 : Int) * 19154708687301039896649955550637891943893877810321 := rfl
  have hBridge19 : (q11EdgeS002G014082P02LogP1 * (q11EdgeS002G014082P02LogY ^ 2)) = q11EdgeS002G014082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 1 q11EdgeS002G014082P02LogP1 q11EdgeS002G014082P02LogP2 q11EdgeS002G014082P02LogP1_exact hBridge19
theorem q11EdgeS002G014082P02LogP3_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P02LogP3 := by
  have hBridge1 : q11EdgeS002G014082P02LogP3 = N3.frac (1499765869360918687328606273500324638540468085790554619890910765625) (83832675572278530664115541711450350795159840376372229402826805957058765369) := rfl
  have hBridge2 : q11EdgeS002G014082P02LogP2 = N3.frac (131023433892200400550008155749648019018900625) (19154708687301039896649955550637891943893877810321) := rfl
  have hBridge3 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt4 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge8 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge10 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge9.trans hBridge8
  have hInt11 : (19154708687301039896649955550637891943893877810321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131023433892200400550008155749648019018900625 : Int) * (11446546810815932733225 : Int) * (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) = (1499765869360918687328606273500324638540468085790554619890910765625 : Int) * 19154708687301039896649955550637891943893877810321 * 4376609268292183276590889 := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogP2 * (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (1499765869360918687328606273500324638540468085790554619890910765625) (83832675572278530664115541711450350795159840376372229402826805957058765369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1499765869360918687328606273500324638540468085790554619890910765625 : Int) * 83832675572278530664115541711450350795159840376372229402826805957058765369 = (1499765869360918687328606273500324638540468085790554619890910765625 : Int) * 83832675572278530664115541711450350795159840376372229402826805957058765369 := rfl
  have hBridge19 : (q11EdgeS002G014082P02LogP2 * (q11EdgeS002G014082P02LogY ^ 2)) = q11EdgeS002G014082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 2 q11EdgeS002G014082P02LogP2 q11EdgeS002G014082P02LogP3 q11EdgeS002G014082P02LogP2_exact hBridge19
theorem q11EdgeS002G014082P02LogP4_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P02LogP4 := by
  have hBridge1 : q11EdgeS002G014082P02LogP4 = N3.frac (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625) (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041) := rfl
  have hBridge2 : q11EdgeS002G014082P02LogP3 = N3.frac (1499765869360918687328606273500324638540468085790554619890910765625) (83832675572278530664115541711450350795159840376372229402826805957058765369) := rfl
  have hBridge3 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt4 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge8 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge10 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge9.trans hBridge8
  have hInt11 : (83832675572278530664115541711450350795159840376372229402826805957058765369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1499765869360918687328606273500324638540468085790554619890910765625 : Int) * (11446546810815932733225 : Int) * (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) = (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625 : Int) * 83832675572278530664115541711450350795159840376372229402826805957058765369 * 4376609268292183276590889 := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogP3 * (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625) (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625 : Int) * 366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 = (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625 : Int) * 366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 := rfl
  have hBridge19 : (q11EdgeS002G014082P02LogP3 * (q11EdgeS002G014082P02LogY ^ 2)) = q11EdgeS002G014082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 3 q11EdgeS002G014082P02LogP3 q11EdgeS002G014082P02LogP4 q11EdgeS002G014082P02LogP3_exact hBridge19
theorem q11EdgeS002G014082P02LogP5_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P02LogP5 := by
  have hBridge1 : q11EdgeS002G014082P02LogP5 = N3.frac (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := rfl
  have hBridge2 : q11EdgeS002G014082P02LogP4 = N3.frac (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625) (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041) := rfl
  have hBridge3 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt4 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge8 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge10 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge9.trans hBridge8
  have hInt11 : (366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17167140228903808604095868230230137415716799793561813612453038188155743178580983625390625 : Int) * (11446546810815932733225 : Int) * (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) = (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625 : Int) * 366902864895365927016079596587310010337302505465647500858040618252996672619359513827190265654123041 * 4376609268292183276590889 := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogP4 * (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625 : Int) * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 = (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625 : Int) * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 := rfl
  have hBridge19 : (q11EdgeS002G014082P02LogP4 * (q11EdgeS002G014082P02LogY ^ 2)) = q11EdgeS002G014082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 4 q11EdgeS002G014082P02LogP4 q11EdgeS002G014082P02LogP5 q11EdgeS002G014082P02LogP4_exact hBridge19
theorem q11EdgeS002G014082P02LogP6_exact : (q11EdgeS002G014082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P02LogP6 := by
  have hBridge1 : q11EdgeS002G014082P02LogP6 = N3.frac (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625) (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161) := rfl
  have hBridge2 : q11EdgeS002G014082P02LogP5 = N3.frac (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := rfl
  have hBridge3 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hInt4 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge8 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge10 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge9.trans hBridge8
  have hInt11 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196504474237988791822690450124873338696755898132776782671549906886239120209782635797558024844130192164541015625 : Int) * (11446546810815932733225 : Int) * (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 : Int) = (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625 : Int) * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 * 4376609268292183276590889 := rfl
  have hBridge15 : (q11EdgeS002G014082P02LogP5 * (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625) (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625 : Int) * 7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 = (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625 : Int) * 7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 := rfl
  have hBridge19 : (q11EdgeS002G014082P02LogP5 * (q11EdgeS002G014082P02LogY ^ 2)) = q11EdgeS002G014082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02LogY ^ 2) 5 q11EdgeS002G014082P02LogP5 q11EdgeS002G014082P02LogP6 q11EdgeS002G014082P02LogP5_exact hBridge19
def q11EdgeS002G014082P02LogPositive : QI := ⟨((1411688547327 : Rat) / 1099511627776), ((1411688547329 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P02LogPositive_exact : logPos q11EdgeS002G014082P02LogArgument q11EdgeS002G014082P02LogK = q11EdgeS002G014082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P02LogArgument q11EdgeS002G014082P02LogK q11EdgeS002G014082P02LogDown q11EdgeS002G014082P02LogUp q11EdgeS002G014082P02LogY q11EdgeS002G014082P02LogH0 q11EdgeS002G014082P02LogP6 q11EdgeS002G014082P02LogPositive
    q11EdgeS002G014082P02LogDown_exact q11EdgeS002G014082P02LogUp_exact q11EdgeS002G014082P02LogY_exact q11EdgeS002G014082P02LogH0_exact q11EdgeS002G014082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02LogDown = N3.frac (992523091891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P02LogUp = N3.frac (248130772973) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G014082P02LogY = N3.frac (-106988535885) (2092034719667) := rfl
  have hBridge7 : q11EdgeS002G014082P02LogH0 = N3.frac (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524) (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449) := rfl
  have hBridge8 : q11EdgeS002G014082P02LogP6 = N3.frac (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625) (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (992523091891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992523091890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2092034719667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092034719666 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-106988535885 : Int) * 1 < (0 : Int) * 2092034719667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106988535884 rfl
  have hBridge16 : q11EdgeS002G014082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082P02LogY) = N3.frac (106988535885) (2092034719667) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106988535885) (2092034719667))
  have hInt18 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-106988535885 : Int) * (1607192603591340010029714859550654367599638543080894576884402781286120663656961180129721185193650704995920272816715282940524 : Int) * (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) = (-171951183543438660538300408167352919783165909579439407896898818462423927076102806550360623977135629125611564886850133076710180294703740 : Int) * 2092034719667 * 1605790479064013247685697828159215080887656867136399443624497654580521311075783411941973981720393457112910569908561425573449 := rfl
  have hBridge22 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0) = N3.frac (-171951183543438660538300408167352919783165909579439407896898818462423927076102806550360623977135629125611564886850133076710180294703740) (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-171951183543438660538300408167352919783165909579439407896898818462423927076102806550360623977135629125611564886850133076710180294703740 : Int) * (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) = (-343902367086877321076600816334705839566331819158878815793797636924847854152205613100721247954271258251223129773700266153420360589407480 : Int) * 1 * 3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) = N3.frac (-343902367086877321076600816334705839566331819158878815793797636924847854152205613100721247954271258251223129773700266153420360589407480) (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14702647403580727747089978666766282428464249082980080710184746406635356237494089100643427086220041376137588544674110954023525009825885119344277497323970205768387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106988535885 : Int) * (2249297662899912218609715251533136365256894228920196237535209098668496967307177295075616896478925445337317559807062336056523681640625 : Int) * (14702647403580727747089978666766282428464249082980080710184746406635356237494089100643427086220041376137588544674110954023525009825885119344277497323970205768387 : Int) = (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * 2092034719667 * 7027917493606905468787381400568954436307687527418541436451456553729515191739273648141272345160258653391734663109969129402950219639312459634593706161 := rfl
  have hBridge32 : ((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) = N3.frac (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125) (14702647403580727747089978666766282428464249082980080710184746406635356237494089100643427086220041376137588544674110954023525009825885119344277497323970205768387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2092034719667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-106988535885 : Int) * (-106988535885 : Int) * (4376609268292183276590889 : Int) = (11446546810815932733225 : Int) * 2092034719667 * 2092034719667 := rfl
  have hBridge37 : (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) = N3.frac (11446546810815932733225) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082P02LogY ^ 2) = (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogY) := pow_two q11EdgeS002G014082P02LogY
  have hBridge39 : (q11EdgeS002G014082P02LogY ^ 2) = N3.frac (11446546810815932733225) (4376609268292183276590889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4376609268292183276590889 - (11446546810815932733225 : Int) * 1) * (4376609268292183276590889 : Int) = (4365162721481367343857664 : Int) * 1 * 4376609268292183276590889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2)) = N3.frac (4365162721481367343857664) (4376609268292183276590889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14702647403580727747089978666766282428464249082980080710184746406635356237494089100643427086220041376137588544674110954023525009825885119344277497323970205768387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4376609268292183276590889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14664194224091465477156388575646904024475206839485623992583402688334648308274873119392122877159006383118640740496459764473086308286554843849084228073805905395712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4365162721481367343857664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * 4376609268292183276590889 * (14664194224091465477156388575646904024475206839485623992583402688334648308274873119392122877159006383118640740496459764473086308286554843849084228073805905395712 : Int) = (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * 14702647403580727747089978666766282428464249082980080710184746406635356237494089100643427086220041376137588544674110954023525009825885119344277497323970205768387 * (4365162721481367343857664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))) = N3.frac (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125) (14664194224091465477156388575646904024475206839485623992583402688334648308274873119392122877159006383118640740496459764473086308286554843849084228073805905395712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14664194224091465477156388575646904024475206839485623992583402688334648308274873119392122877159006383118640740496459764473086308286554843849084228073805905395712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) = (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * 1 * 14664194224091465477156388575646904024475206839485623992583402688334648308274873119392122877159006383118640740496459764473086308286554843849084228073805905395712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2)))) = N3.frac (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125) (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G014082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G014082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((248130772973 : Int) * 1099511627776 - (992523091891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G014082P02LogUp - q11EdgeS002G014082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992523091891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (992523091891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (992523091891 : Int) = (1 : Int) * 1099511627776 * (992523091891 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082P02LogUp - q11EdgeS002G014082P02LogDown) / q11EdgeS002G014082P02LogDown) = N3.frac (1) (992523091891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-343902367086877321076600816334705839566331819158878815793797636924847854152205613100721247954271258251223129773700266153420360589407480 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 - (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * 3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483) * (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) = (-750594896318419050276513190634504851330719285748746256930893390221303149066311284344108032424689783607777911563951043189593650787599804407205897928563094791485 : Int) * 3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) = N3.frac (-750594896318419050276513190634504851330719285748746256930893390221303149066311284344108032424689783607777911563951043189593650787599804407205897928563094791485) (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-750594896318419050276513190634504851330719285748746256930893390221303149066311284344108032424689783607777911563951043189593650787599804407205897928563094791485 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) * (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 : Int) = (4488873474738128223152957840859733054758935403766774606156103838754992272188397382087323515136718811920257393955195988367148625711827075187963668576854652281656934023744480927 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogK : Rat) * L2.lo)) = N3.frac (4488873474738128223152957840859733054758935403766774606156103838754992272188397382087323515136718811920257393955195988367148625711827075187963668576854652281656934023744480927) (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-343902367086877321076600816334705839566331819158878815793797636924847854152205613100721247954271258251223129773700266153420360589407480 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 + (240649063723213891564075484998284761280885695454477819960777702603872993505757609852254872117447845154711205677058522417615313301560323486328125 : Int) * 3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483) * (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) = (-750594896318418568978385744206721723179749289179223695159502481265663227510906076598121020909470079098033676668260733767182296670554969176579294807916122135235 : Int) * 3359369434712620587170123092458334260387567963560184875094710721214059899495145852394436318919031108428148851285098507772800263433321483 * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) = N3.frac (-750594896318418568978385744206721723179749289179223695159502481265663227510906076598121020909470079098033676668260733767182296670554969176579294807916122135235) (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992523091891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-750594896318418568978385744206721723179749289179223695159502481265663227510906076598121020909470079098033676668260733767182296670554969176579294807916122135235 : Int) * 992523091891 + (1 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) * (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) = (-750594896311031237467462115365581501294102989075031207383006704617345466256406256728058071355916595689592401950715502774752490251087408764528708979492841511619 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 * 992523091891 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogUp - q11EdgeS002G014082P02LogDown) / q11EdgeS002G014082P02LogDown)) = N3.frac (-750594896311031237467462115365581501294102989075031207383006704617345466256406256728058071355916595689592401950715502774752490251087408764528708979492841511619) (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-750594896311031237467462115365581501294102989075031207383006704617345466256406256728058071355916595689592401950715502774752490251087408764528708979492841511619 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856) * (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 : Int) = (4488873474741651006825154834445803504356185715260343958102153477714611463740792454215802809616588683554539330834542142960597169869336333175534562464067790920971148838919444833 : Int) * 7332097112045732738578194287823452012237603419742811996291701344167324154137436559696061438579503191559320370248229882236543154143277421924542114036902952697856 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogUp - q11EdgeS002G014082P02LogDown) / q11EdgeS002G014082P02LogDown)) + ((q11EdgeS002G014082P02LogK : Rat) * L2.hi)) = N3.frac (4488873474741651006825154834445803504356185715260343958102153477714611463740792454215802809616588683554539330834542142960597169869336333175534562464067790920971148838919444833) (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411688547327 : Int) * 3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 ≤ (4488873474738128223152957840859733054758935403766774606156103838754992272188397382087323515136718811920257393955195988367148625711827075187963668576854652281656934023744480927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2557649152215010895817365468316753775606683174284634428549029028687209657860560966664422906623582430366805803815764657795992736529354761629711808813807698844731658741955428352 rfl
  have hInt115 : (4488873474738128223152957840859733054758935403766774606156103838754992272188397382087323515136718811920257393955195988367148625711827075187963668576854652281656934023744480927 : Int) * 1099511627776 < ((1411688547327 : Int)+1) * 3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938567198362216095158107119184510802372215551102372329326271065997068903797075942675511174730321908259731695730395983987026879665979397231706969623283629155268341258044571647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogK : Rat) * L2.lo))) = N3.frac (1411688547327) 1099511627776 := root129_rdn_cert (1411688547327 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411688547329 : Int)-1) * 3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 < (4488873474741651006825154834445803504356185715260343958102153477714611463740792454215802809616588683554539330834542142960597169869336333175534562464067790920971148838919444833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2934774411357815116795644476900342801645264363444099536061733370865985243628122138398262650539179874864244455878352307933391904038024116897379247943050450613091209270062481407 rfl
  have hInt119 : (4488873474741651006825154834445803504356185715260343958102153477714611463740792454215802809616588683554539330834542142960597169869336333175534562464067790920971148838919444833 : Int) * 1099511627776 ≤ (1411688547329 : Int) * 3496216350577226990975472587501264577978898725387006757875300094684278561657636909339934081353904338626537499546160641783019616195334158861418778437091328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561441939219411874179828110600921776333634361942907221813566723818293318029514770941671430814724463762293043667808333849627712157310041964039530494040877386908790729937518592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogUp - q11EdgeS002G014082P02LogDown) / q11EdgeS002G014082P02LogDown)) + ((q11EdgeS002G014082P02LogK : Rat) * L2.hi))) = N3.frac (1411688547329) 1099511627776 := root129_rup_cert (1411688547329 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082P02LogPositive.lo = N3.frac (1411688547327) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082P02LogPositive.hi = N3.frac (1411688547329) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411688547327 : Int) * 1099511627776 = (1411688547327 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogK : Rat) * L2.lo))) = q11EdgeS002G014082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411688547329 : Int) * 1099511627776 = (1411688547329 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082P02LogY * q11EdgeS002G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P02LogY) * q11EdgeS002G014082P02LogP6) / ((1 : Rat) - (q11EdgeS002G014082P02LogY ^ 2))))) + ((q11EdgeS002G014082P02LogUp - q11EdgeS002G014082P02LogDown) / q11EdgeS002G014082P02LogDown)) + ((q11EdgeS002G014082P02LogK : Rat) * L2.hi))) = q11EdgeS002G014082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082P02LogValue : QI := ⟨((1411688547327 : Rat) / 1099511627776), ((1411688547329 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P02LogValue_exact : logI q11EdgeS002G014082P02LogArgument = q11EdgeS002G014082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P02LogArgument q11EdgeS002G014082P02LogK q11EdgeS002G014082P02LogPositive q11EdgeS002G014082P02LogValue q11EdgeS002G014082P02LogK_exact q11EdgeS002G014082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02LogArgument = N3.frac (22271420766057350316576426490267844828441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (22271420766057350316576426490267844828441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22271420766057350316576426490267844828440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P02LogPositive.lo = N3.frac (1411688547327) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P02LogPositive.hi = N3.frac (1411688547329) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082P02LogValue.lo = N3.frac (1411688547327) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P02LogValue.hi = N3.frac (1411688547329) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1411688547327 : Int) * 1099511627776 = (1411688547327 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P02LogPositive.lo = q11EdgeS002G014082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1411688547329 : Int) * 1099511627776 = (1411688547329 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082P02LogPositive.hi = q11EdgeS002G014082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P02AtanMagnitude : Rat := ((148669704447549734021 : Rat) / 12989986356250000000)
def q11EdgeS002G014082P02AtanReduced : Rat := ((12989986356250000000 : Rat) / 148669704447549734021)
def q11EdgeS002G014082P02AtanRatio : Rat := ((12989986356250000000 : Rat) / 148669704447549734021)
def q11EdgeS002G014082P02AtanDown : Rat := ((96069613485 : Rat) / 1099511627776)
def q11EdgeS002G014082P02AtanUp : Rat := ((48034806743 : Rat) / 549755813888)
def q11EdgeS002G014082P02AtanIndex : Nat := 0
theorem q11EdgeS002G014082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P02AtanArgument = q11EdgeS002G014082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P02AtanArgument = N3.frac (148669704447549734021) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (148669704447549734021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148669704447549734021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P02AtanMagnitude = N3.frac (148669704447549734021) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148669704447549734021 : Int) * 12989986356250000000 = (148669704447549734021 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082P02AtanArgument = q11EdgeS002G014082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P02AtanMagnitude = q11EdgeS002G014082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P02AtanMagnitude = N3.frac (148669704447549734021) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (148669704447549734021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135679718091299734020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (148669704447549734021 : Int) = (12989986356250000000 : Int) * 1 * (148669704447549734021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P02AtanMagnitude) = N3.frac (12989986356250000000) (148669704447549734021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P02AtanReduced = N3.frac (12989986356250000000) (148669704447549734021) := rfl
  have hInt14 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 148669704447549734021 = (12989986356250000000 : Int) * 148669704447549734021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P02AtanMagnitude) = q11EdgeS002G014082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P02AtanIndex_exact : atIdx q11EdgeS002G014082P02AtanReduced = q11EdgeS002G014082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P02AtanReduced = N3.frac (12989986356250000000) (148669704447549734021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148669704447549734021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148669704447549734020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 148669704447549734021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44749813597549734020 rfl
  have hBridge13 : q11EdgeS002G014082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P02AtanIndex]
theorem q11EdgeS002G014082P02AtanRatio_exact : (q11EdgeS002G014082P02AtanReduced - (q11EdgeS002G014082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P02AtanReduced * ((q11EdgeS002G014082P02AtanIndex : Rat) / 4)) = q11EdgeS002G014082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P02AtanReduced = N3.frac (12989986356250000000) (148669704447549734021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 148669704447549734021) * (148669704447549734021 : Int) = (12989986356250000000 : Int) * 148669704447549734021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P02AtanReduced - ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (148669704447549734021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148669704447549734021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P02AtanReduced * ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P02AtanReduced * ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (148669704447549734021 : Int) = (12989986356250000000 : Int) * 148669704447549734021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P02AtanReduced - ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P02AtanReduced * ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (148669704447549734021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P02AtanRatio = N3.frac (12989986356250000000) (148669704447549734021) := rfl
  have hInt35 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148669704447549734021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 148669704447549734021 = (12989986356250000000 : Int) * 148669704447549734021 := rfl
  have hBridge38 : ((q11EdgeS002G014082P02AtanReduced - ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P02AtanReduced * ((q11EdgeS002G014082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P02AtanDown_exact : rdn q11EdgeS002G014082P02AtanRatio = q11EdgeS002G014082P02AtanDown := by
  have hBridge1 : q11EdgeS002G014082P02AtanRatio = N3.frac (12989986356250000000) (148669704447549734021) := rfl
  have hInt2 : 0 < (148669704447549734021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96069613485 : Int) * 148669704447549734021 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143180128487975126815 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((96069613485 : Int)+1) * 148669704447549734021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5489575959574607205 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P02AtanRatio) = N3.frac (96069613485) 1099511627776 := root129_rdn_cert (96069613485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96069613485 : Int) * 1099511627776 = (96069613485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P02AtanRatio) = q11EdgeS002G014082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P02AtanUp_exact : rup q11EdgeS002G014082P02AtanRatio = q11EdgeS002G014082P02AtanUp := by
  have hBridge1 : q11EdgeS002G014082P02AtanRatio = N3.frac (12989986356250000000) (148669704447549734021) := rfl
  have hInt2 : 0 < (148669704447549734021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96069613486 : Int)-1) * 148669704447549734021 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143180128487975126814 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (96069613486 : Int) * 148669704447549734021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5489575959574607206 rfl
  have hBridge5 : (rup q11EdgeS002G014082P02AtanRatio) = N3.frac (96069613486) 1099511627776 := root129_rup_cert (96069613486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P02AtanUp = N3.frac (48034806743) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96069613486 : Int) * 549755813888 = (48034806743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P02AtanRatio) = q11EdgeS002G014082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P02AtanH0 : Rat := ((198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G014082P02AtanH1 : Rat := ((163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G014082P02AtanH2 : Rat := ((135309720919433267499481461732147178804160813639712769734481701988833397877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G014082P02AtanH3 : Rat := ((15981654603683749426194533210922226382500171528311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G014082P02AtanH4 : Rat := ((13215119680044505277160911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P02AtanP1 : Rat := ((9229370635157293845225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082P02AtanP2 : Rat := ((85181282321103749617396441289495666255300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082P02AtanP3 : Rat := ((786169625719438078944673922334258744900087732218416386844595765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082P02AtanP4 : Rat := ((7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082P02AtanP5 : Rat := ((66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082P02AtanP6 : Rat := ((618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082P02AtanH6_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 6 0 = q11EdgeS002G014082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P02AtanH5_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 5 1 = q11EdgeS002G014082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9229370635157293845225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH6)) = q11EdgeS002G014082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P02AtanDown ^ 2) 5 0 q11EdgeS002G014082P02AtanH6 q11EdgeS002G014082P02AtanH5 q11EdgeS002G014082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b6c0c5dce4e80ccf : q11EdgeS002G014082P02AtanH4 = N3.frac (13215119680044505277160911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanH4_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 4 2 = q11EdgeS002G014082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH4 = N3.frac (13215119680044505277160911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6c0c5dce4e80ccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9229370635157293845225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9229370635157293845225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH5) = N3.frac (-9229370635157293845225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9229370635157293845225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215119680044505277160911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH5)) = N3.frac (13215119680044505277160911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215119680044505277160911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215119680044505277160911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH5)) = q11EdgeS002G014082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P02AtanDown ^ 2) 4 1 q11EdgeS002G014082P02AtanH5 q11EdgeS002G014082P02AtanH4 q11EdgeS002G014082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_735279193e93d108 : q11EdgeS002G014082P02AtanH3 = N3.frac (15981654603683749426194533210922226382500171528311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanH3_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 3 3 = q11EdgeS002G014082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH3 = N3.frac (15981654603683749426194533210922226382500171528311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_735279193e93d108
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P02AtanH4 = N3.frac (13215119680044505277160911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6c0c5dce4e80ccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9229370635157293845225 : Int) * (13215119680044505277160911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13551915279454667720857135565269547673583777775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH4) = N3.frac (-13551915279454667720857135565269547673583777775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13551915279454667720857135565269547673583777775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15981654603683749426194533210922226382500171528311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH4)) = N3.frac (15981654603683749426194533210922226382500171528311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15981654603683749426194533210922226382500171528311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15981654603683749426194533210922226382500171528311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH4)) = q11EdgeS002G014082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P02AtanDown ^ 2) 3 2 q11EdgeS002G014082P02AtanH4 q11EdgeS002G014082P02AtanH3 q11EdgeS002G014082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2ef028d996f52fe : q11EdgeS002G014082P02AtanH2 = N3.frac (135309720919433267499481461732147178804160813639712769734481701988833397877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanH2_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 2 4 = q11EdgeS002G014082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH2 = N3.frac (135309720919433267499481461732147178804160813639712769734481701988833397877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2ef028d996f52fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P02AtanH3 = N3.frac (15981654603683749426194533210922226382500171528311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_735279193e93d108
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9229370635157293845225 : Int) * (15981654603683749426194533210922226382500171528311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-147500613700465175686489165011509382911089283941978008176395102139664975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH3) = N3.frac (-147500613700465175686489165011509382911089283941978008176395102139664975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-147500613700465175686489165011509382911089283941978008176395102139664975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135309720919433267499481461732147178804160813639712769734481701988833397877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH3)) = N3.frac (135309720919433267499481461732147178804160813639712769734481701988833397877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135309720919433267499481461732147178804160813639712769734481701988833397877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135309720919433267499481461732147178804160813639712769734481701988833397877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH3)) = q11EdgeS002G014082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P02AtanDown ^ 2) 2 3 q11EdgeS002G014082P02AtanH3 q11EdgeS002G014082P02AtanH2 q11EdgeS002G014082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47314ffc582b9770 : q11EdgeS002G014082P02AtanH1 = N3.frac (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanH1_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 1 5 = q11EdgeS002G014082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH1 = N3.frac (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47314ffc582b9770
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P02AtanH2 = N3.frac (135309720919433267499481461732147178804160813639712769734481701988833397877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2ef028d996f52fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9229370635157293845225 : Int) * (135309720919433267499481461732147178804160813639712769734481701988833397877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-249764712981029197240310672342066973472533869594762915685719443319326337890296255411795136317465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH2) = N3.frac (-249764712981029197240310672342066973472533869594762915685719443319326337890296255411795136317465) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-249764712981029197240310672342066973472533869594762915685719443319326337890296255411795136317465 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH2)) = N3.frac (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH2)) = q11EdgeS002G014082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P02AtanDown ^ 2) 1 4 q11EdgeS002G014082P02AtanH2 q11EdgeS002G014082P02AtanH1 q11EdgeS002G014082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee80100fb5671c5f : q11EdgeS002G014082P02AtanH0 = N3.frac (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanH0_exact : hsum (-q11EdgeS002G014082P02AtanDown ^ 2) 0 6 = q11EdgeS002G014082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge8 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (-9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P02AtanH0 = N3.frac (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee80100fb5671c5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P02AtanH1 = N3.frac (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47314ffc582b9770
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9229370635157293845225 : Int) * (163721707626966988752695739358029311903990646612677974538865045472352939871438433585532695285163957 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-503682773570045692349318060495220107394682005536450623916140318920118885605021808161808329022604799155854787230368851775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH1) = N3.frac (-503682773570045692349318060495220107394682005536450623916140318920118885605021808161808329022604799155854787230368851775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-503682773570045692349318060495220107394682005536450623916140318920118885605021808161808329022604799155854787230368851775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH1)) = N3.frac (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P02AtanDown ^ 2)) * q11EdgeS002G014082P02AtanH1)) = q11EdgeS002G014082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P02AtanDown ^ 2) 0 5 q11EdgeS002G014082P02AtanH1 q11EdgeS002G014082P02AtanH0 q11EdgeS002G014082P02AtanH1_exact hBridge33
theorem q11EdgeS002G014082P02AtanP0_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c693b24f3534135 : q11EdgeS002G014082P02AtanP1 = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanP1_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP1 = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c693b24f3534135
  have hBridge2 : q11EdgeS002G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge10 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9229370635157293845225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02AtanP0 * (q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9229370635157293845225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9229370635157293845225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P02AtanP0 * (q11EdgeS002G014082P02AtanDown ^ 2)) = q11EdgeS002G014082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02AtanDown ^ 2) 0 q11EdgeS002G014082P02AtanP0 q11EdgeS002G014082P02AtanP1 q11EdgeS002G014082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a5f474c010aae6c : q11EdgeS002G014082P02AtanP2 = N3.frac (85181282321103749617396441289495666255300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanP2_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP2 = N3.frac (85181282321103749617396441289495666255300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a5f474c010aae6c
  have hBridge2 : q11EdgeS002G014082P02AtanP1 = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c693b24f3534135
  have hBridge3 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge10 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9229370635157293845225 : Int) * (9229370635157293845225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (85181282321103749617396441289495666255300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02AtanP1 * (q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (85181282321103749617396441289495666255300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85181282321103749617396441289495666255300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (85181282321103749617396441289495666255300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P02AtanP1 * (q11EdgeS002G014082P02AtanDown ^ 2)) = q11EdgeS002G014082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02AtanDown ^ 2) 1 q11EdgeS002G014082P02AtanP1 q11EdgeS002G014082P02AtanP2 q11EdgeS002G014082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ff7b3d7ee5a7d32 : q11EdgeS002G014082P02AtanP3 = N3.frac (786169625719438078944673922334258744900087732218416386844595765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanP3_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP3 = N3.frac (786169625719438078944673922334258744900087732218416386844595765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ff7b3d7ee5a7d32
  have hBridge2 : q11EdgeS002G014082P02AtanP2 = N3.frac (85181282321103749617396441289495666255300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a5f474c010aae6c
  have hBridge3 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge10 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85181282321103749617396441289495666255300625 : Int) * (9229370635157293845225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (786169625719438078944673922334258744900087732218416386844595765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02AtanP2 * (q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (786169625719438078944673922334258744900087732218416386844595765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (786169625719438078944673922334258744900087732218416386844595765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (786169625719438078944673922334258744900087732218416386844595765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P02AtanP2 * (q11EdgeS002G014082P02AtanDown ^ 2)) = q11EdgeS002G014082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02AtanDown ^ 2) 2 q11EdgeS002G014082P02AtanP2 q11EdgeS002G014082P02AtanP3 q11EdgeS002G014082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0f93e71e14c0ba53 : q11EdgeS002G014082P02AtanP4 = N3.frac (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanP4_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP4 = N3.frac (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f93e71e14c0ba53
  have hBridge2 : q11EdgeS002G014082P02AtanP3 = N3.frac (786169625719438078944673922334258744900087732218416386844595765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ff7b3d7ee5a7d32
  have hBridge3 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge10 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (786169625719438078944673922334258744900087732218416386844595765625 : Int) * (9229370635157293845225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02AtanP3 * (q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P02AtanP3 * (q11EdgeS002G014082P02AtanDown ^ 2)) = q11EdgeS002G014082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02AtanDown ^ 2) 3 q11EdgeS002G014082P02AtanP3 q11EdgeS002G014082P02AtanP4 q11EdgeS002G014082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6747f426be0de3fa : q11EdgeS002G014082P02AtanP5 = N3.frac (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanP5_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP5 = N3.frac (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6747f426be0de3fa
  have hBridge2 : q11EdgeS002G014082P02AtanP4 = N3.frac (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f93e71e14c0ba53
  have hBridge3 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge10 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7255850857867582197941294760905573185950564290395812764786797300751654994360909125390625 : Int) * (9229370635157293845225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02AtanP4 * (q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P02AtanP4 * (q11EdgeS002G014082P02AtanDown ^ 2)) = q11EdgeS002G014082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02AtanDown ^ 2) 4 q11EdgeS002G014082P02AtanP4 q11EdgeS002G014082P02AtanP5 q11EdgeS002G014082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2fe794c2820a9323 : q11EdgeS002G014082P02AtanP6 = N3.frac (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanP6_exact : (q11EdgeS002G014082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P02AtanP6 = N3.frac (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fe794c2820a9323
  have hBridge2 : q11EdgeS002G014082P02AtanP5 = N3.frac (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6747f426be0de3fa
  have hBridge3 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96069613485 : Int) * (96069613485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9229370635157293845225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P02AtanDown ^ 2) = (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanDown) := pow_two q11EdgeS002G014082P02AtanDown
  have hBridge10 : (q11EdgeS002G014082P02AtanDown ^ 2) = N3.frac (9229370635157293845225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66966936840683922537941250267969186502013517233009545062276359970267041857353543870629370367056358086416015625 : Int) * (9229370635157293845225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P02AtanP5 * (q11EdgeS002G014082P02AtanDown ^ 2)) = N3.frac (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P02AtanP5 * (q11EdgeS002G014082P02AtanDown ^ 2)) = q11EdgeS002G014082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P02AtanDown ^ 2) 5 q11EdgeS002G014082P02AtanP5 q11EdgeS002G014082P02AtanP6 q11EdgeS002G014082P02AtanP5_exact hBridge19
def q11EdgeS002G014082P02AtanSeries : QI := ⟨((299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Rat) / (1001 * 2 ^ 520)), ((299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G014082P02AtanShifted : QI := ⟨((299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Rat) / (1001 * 2 ^ 520)), ((299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G014082P02AtanPositive : QI := ⟨((486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G014082P02AtanValue : QI := ⟨((407820643867 : Rat) / 274877906944), ((815641287735 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0c2e46ff58197c67 : q11EdgeS002G014082P02AtanSeries.lo = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_999e53ccaba2be06 : q11EdgeS002G014082P02AtanSeries.hi = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanSeries_exact : atser q11EdgeS002G014082P02AtanRatio = q11EdgeS002G014082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P02AtanRatio q11EdgeS002G014082P02AtanDown q11EdgeS002G014082P02AtanUp q11EdgeS002G014082P02AtanH0 q11EdgeS002G014082P02AtanP6 q11EdgeS002G014082P02AtanSeries
    q11EdgeS002G014082P02AtanDown_exact q11EdgeS002G014082P02AtanUp_exact q11EdgeS002G014082P02AtanH0_exact q11EdgeS002G014082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02AtanDown = N3.frac (96069613485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P02AtanUp = N3.frac (48034806743) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082P02AtanH0 = N3.frac (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee80100fb5671c5f
  have hBridge7 : q11EdgeS002G014082P02AtanP6 = N3.frac (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fe794c2820a9323
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (96069613485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96069613485 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (96069613485 : Int) * (198329557839121915711156458183736694215992664042313759864044630134709748009691750178320883873548008221408689454671188138177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (19053443964255394254163549840073149326342050340140540595235873765831348973952834473624467140035326765422335098130656472200381162516845 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanH0) = N3.frac (19053443964255394254163549840073149326342050340140540595235873765831348973952834473624467140035326765422335098130656472200381162516845) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (96069613485 : Int) * (618062680403841354986900535973209511196314859320121621202989556606245469977914226296600114691941146318667731230773069811679931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) = N3.frac (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) / (13 : Rat)) = N3.frac (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((19053443964255394254163549840073149326342050340140540595235873765831348973952834473624467140035326765422335098130656472200381162516845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanH0) - ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) / (13 : Rat))) = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((19053443964255394254163549840073149326342050340140540595235873765831348973952834473624467140035326765422335098130656472200381162516845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (59377042815900122682850211729085576055555748491246234032162787429653530637810391206797195988061455771202239579482232154555012771246065673828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (299444604692599774950558775189075121261871319794666461606388418699529025301523942269170977450962681871073436204826733206443859152947190111058140373404716716985 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanH0) + ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) / (13 : Rat))) = N3.frac (299444604692599774950558775189075121261871319794666461606388418699529025301523942269170977450962681871073436204826733206443859152947190111058140373404716716985) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48034806743 : Int) * 1099511627776 - (96069613485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082P02AtanUp - q11EdgeS002G014082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((299444604692599774950558775189075121261871319794666461606388418699529025301523942269170977450962681871073436204826733206443859152947190111058140373404716716985 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanH0) + ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P02AtanUp - q11EdgeS002G014082P02AtanDown)) = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P02AtanSeries.lo = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c2e46ff58197c67
  have hBridge52 : q11EdgeS002G014082P02AtanSeries.hi = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_999e53ccaba2be06
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanH0) - ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) / (13 : Rat))) = q11EdgeS002G014082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanH0) + ((q11EdgeS002G014082P02AtanDown * q11EdgeS002G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P02AtanUp - q11EdgeS002G014082P02AtanDown)) = q11EdgeS002G014082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1485221ccda9ec5e : q11EdgeS002G014082P02AtanShifted.lo = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdd6699171e232b1 : q11EdgeS002G014082P02AtanShifted.hi = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanShifted_exact : atanS q11EdgeS002G014082P02AtanReduced = q11EdgeS002G014082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P02AtanReduced q11EdgeS002G014082P02AtanRatio q11EdgeS002G014082P02AtanIndex q11EdgeS002G014082P02AtanSeries q11EdgeS002G014082P02AtanShifted
    q11EdgeS002G014082P02AtanIndex_exact q11EdgeS002G014082P02AtanRatio_exact q11EdgeS002G014082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02AtanSeries.lo = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c2e46ff58197c67
  have hBridge5 : q11EdgeS002G014082P02AtanSeries.hi = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_999e53ccaba2be06
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P02AtanSeries.lo) = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P02AtanSeries.hi) = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P02AtanShifted.lo = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1485221ccda9ec5e
  have hBridge17 : q11EdgeS002G014082P02AtanShifted.hi = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdd6699171e232b1
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P02AtanSeries.lo) = q11EdgeS002G014082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P02AtanSeries.hi) = q11EdgeS002G014082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d56225006247c6d1 : q11EdgeS002G014082P02AtanPositive.lo = N3.frac (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93dab386479b3309 : q11EdgeS002G014082P02AtanPositive.hi = N3.frac (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P02AtanPositive_exact : atanP q11EdgeS002G014082P02AtanMagnitude = q11EdgeS002G014082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P02AtanMagnitude q11EdgeS002G014082P02AtanReduced q11EdgeS002G014082P02AtanShifted q11EdgeS002G014082P02AtanPositive
    q11EdgeS002G014082P02AtanReduced_exact q11EdgeS002G014082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02AtanMagnitude = N3.frac (148669704447549734021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (148669704447549734021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135679718091299734020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P02AtanShifted.lo = N3.frac (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1485221ccda9ec5e
  have hBridge24 : q11EdgeS002G014082P02AtanShifted.hi = N3.frac (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdd6699171e232b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (299444604695724645249425083412688100088894279266720808347196054821539041418108939379729562836703108280239991667957719964496387182465533534713107946996313183161 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P02AtanShifted.hi) = N3.frac (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (299444604692590630885965126570181962329265040615953906021120766779488072232259775625452754650716835102891274740637968061548618889195388639091368479290947185735 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P02AtanShifted.lo) = N3.frac (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P02AtanPositive.lo = N3.frac (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d56225006247c6d1
  have hBridge46 : q11EdgeS002G014082P02AtanPositive.hi = N3.frac (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93dab386479b3309
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P02AtanShifted.hi) = q11EdgeS002G014082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P02AtanShifted.lo) = q11EdgeS002G014082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P02AtanValue_exact : atanI q11EdgeS002G014082P02AtanArgument = q11EdgeS002G014082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P02AtanArgument q11EdgeS002G014082P02AtanMagnitude q11EdgeS002G014082P02AtanPositive q11EdgeS002G014082P02AtanValue
    q11EdgeS002G014082P02AtanMagnitude_exact q11EdgeS002G014082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02AtanArgument = N3.frac (148669704447549734021) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (148669704447549734021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148669704447549734021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P02AtanPositive.lo = N3.frac (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d56225006247c6d1
  have hBridge10 : q11EdgeS002G014082P02AtanPositive.hi = N3.frac (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93dab386479b3309
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1631282575468 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233655515776601013117752929706136373492045022976263901036174300037017454032579473617981433721278076746258183672760262181321833797459206691345071937353578488901416527748661248 rfl
  have hInt13 : (486139914430648658015376677546511578071874251590331187455947812276970344515586164111602328776257686449928573544644569110532692114698815679918718529696246981005654720583062423 : Int) * 1099511627776 < ((1631282575468 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 94010884073802788070567358946306301644840845832646884391103165909405538987528449325833902520544929384545573408408500926700813582783921153293113674342959111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P02AtanPositive.lo) = N3.frac (1631282575468) 1099511627776 := root129_rdn_cert (1631282575468 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1631282575470 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234614342245501065873300063475132171579281827805451965175147960486234265566707160017904079076359781409575942932955740279364498231694776984188989532832587967319828135344603135 rfl
  have hInt17 : (486139914430947540917583013852795813889914283538465427496945512956812300746976049876762758731019087382983061004597404377292416952243001866028226781141507686816865973348576361 : Int) * 1099511627776 ≤ (1631282575470 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93052057604902735315020225177310503557604041003458820252129505460188727453400762925911257165463224721227814148213022828658149148548350860449196078863949632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G014082P02AtanPositive.hi) = N3.frac (1631282575470) 1099511627776 := root129_rup_cert (1631282575470 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P02AtanValue.lo = N3.frac (407820643867) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G014082P02AtanValue.hi = N3.frac (815641287735) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631282575468 : Int) * 274877906944 = (407820643867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P02AtanPositive.lo) = q11EdgeS002G014082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631282575470 : Int) * 549755813888 = (815641287735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P02AtanPositive.hi) = q11EdgeS002G014082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P02 : EV := ⟨⟨((-59424434163 : Rat) / 137438953472), ((-475395473301 : Rat) / 1099511627776)⟩, ⟨((1411688547327 : Rat) / 2199023255552), ((1411688547329 : Rat) / 2199023255552)⟩, ⟨((407820643867 : Rat) / 274877906944), ((815641287735 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G014082P02AtU_exact : edge q11EdgeS002G014082P02U q11EdgeS002G014082Y = q11EdgeS002G014082P02 := by
  refine q11Edge082_exact q11EdgeS002G014082P02U q11EdgeS002G014082Y q11EdgeS002G014082P02LogArgument q11EdgeS002G014082P02AtanArgument q11EdgeS002G014082P02LogValue q11EdgeS002G014082P02AtanValue q11EdgeS002G014082P02
    q11EdgeS002G014082P02LogArgument_exact q11EdgeS002G014082P02AtanArgument_exact q11EdgeS002G014082P02LogValue_exact q11EdgeS002G014082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P02U = N3.frac (148669704447549734021) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (148669704447549734021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148669704447549734021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P02LogValue.lo = N3.frac (1411688547327) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P02LogValue.hi = N3.frac (1411688547329) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1411688547327 : Int) * (2199023255552 : Int) = (1411688547327 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) = N3.frac (1411688547327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1411688547329 : Int) * (2199023255552 : Int) = (1411688547329 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) = N3.frac (1411688547329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P02AtanValue.lo = N3.frac (407820643867) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G014082P02AtanValue.hi = N3.frac (815641287735) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1411688547327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787334708225 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) - (1 : Rat)) = N3.frac (-787334708225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148669704447549734021 : Int) * (-787334708225 : Int) * (6908175827864628130649577881600 : Int) = (-4682112734924342186064015640909 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) - (1 : Rat))) = N3.frac (-4682112734924342186064015640909) (6908175827864628130649577881600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (407820643867 : Int) * (269850618275962036353499136 : Int) = (66219807495367752995234375 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.lo) = N3.frac (66219807495367752995234375) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4682112734924342186064015640909 : Int) * 269850618275962036353499136 + (66219807495367752995234375 : Int) * 6908175827864628130649577881600) * (6908175827864628130649577881600 : Int) = (-2986885663042927709386015640909 : Int) * 6908175827864628130649577881600 * 269850618275962036353499136 := rfl
  have hBridge57 : ((q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.lo)) = N3.frac (-2986885663042927709386015640909) (6908175827864628130649577881600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1411688547329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787334708223 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) - (1 : Rat)) = N3.frac (-787334708223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148669704447549734021 : Int) * (-787334708223 : Int) * (172704395696615703266239447040000 : Int) = (-117052818372811215242705291554683 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) - (1 : Rat))) = N3.frac (-117052818372811215242705291554683) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (815641287735 : Int) * (539701236551924072706998272 : Int) = (132439614990897880819921875 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.hi) = N3.frac (132439614990897880819921875) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-117052818372811215242705291554683 : Int) * 539701236551924072706998272 + (132439614990897880819921875 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (-74672141575723893380330291554683 : Int) * 172704395696615703266239447040000 * 539701236551924072706998272 := rfl
  have hBridge77 : ((q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.hi)) = N3.frac (-74672141575723893380330291554683) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6908175827864628130649577881600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-475395473304 : Int) * 6908175827864628130649577881600 ≤ (-2986885663042927709386015640909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1830430698395695124191186518016 rfl
  have hInt80 : (-2986885663042927709386015640909 : Int) * 1099511627776 < ((-475395473304 : Int)+1) * 6908175827864628130649577881600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077745129468933006458391363583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.lo))) = N3.frac (-475395473304) 1099511627776 := root129_rdn_cert (-475395473304 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-475395473301 : Int)-1) * 172704395696615703266239447040000 < (-74672141575723893380330291554683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84410677716259315433391880404991 rfl
  have hInt84 : (-74672141575723893380330291554683 : Int) * 1099511627776 ≤ (-475395473301 : Int) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88293717980356387832847566635008 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.hi))) = N3.frac (-475395473301) 1099511627776 := root129_rup_cert (-475395473301 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P02.g.lo = N3.frac (-59424434163) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-475395473304 : Int) * 137438953472 = (-59424434163 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.lo))) = q11EdgeS002G014082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P02.g.hi = N3.frac (-475395473301) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-475395473301 : Int) * 1099511627776 = (-475395473301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P02AtanValue.hi))) = q11EdgeS002G014082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P02.l.lo = N3.frac (1411688547327) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1411688547327 : Int) * 2199023255552 = (1411688547327 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.lo) = q11EdgeS002G014082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P02.l.hi = N3.frac (1411688547329) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1411688547329 : Int) * 2199023255552 = (1411688547329 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P02LogValue.hi) = q11EdgeS002G014082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P02.a.lo = N3.frac (407820643867) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407820643867 : Int) * 274877906944 = (407820643867 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G014082P02AtanValue.lo = q11EdgeS002G014082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P02.a.hi = N3.frac (815641287735) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815641287735 : Int) * 549755813888 = (815641287735 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G014082P02AtanValue.hi = q11EdgeS002G014082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P02_exact : edge (q11EdgeS002G014082X - pinnedEdge 2) q11EdgeS002G014082Y = q11EdgeS002G014082P02 := by
  rw [q11EdgeS002G014082P02U_exact]
  exact q11EdgeS002G014082P02AtU_exact

end Li2Lean.P0.Q11Data
end
