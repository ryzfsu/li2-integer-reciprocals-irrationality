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
def q11EdgeS002G014082P08U : Rat := ((89767054625437000271 : Rat) / 78536866429483645000)
def q11EdgeS002G014082P08LogArgument : Rat := ((8226863841661751496935247075986854073441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082P08AtanArgument : Rat := ((89767054625437000271 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082P08U_exact : q11EdgeS002G014082X - pinnedEdge 8 = q11EdgeS002G014082P08U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (40 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (89767054625437000271 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 8) = N3.frac (89767054625437000271) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P08U = N3.frac (89767054625437000271) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89767054625437000271 : Int) * 78536866429483645000 = (89767054625437000271 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 8) = q11EdgeS002G014082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P08LogArgument_exact : q11EdgeS002G014082P08U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P08LogArgument := by
  have hBridge1 : q11EdgeS002G014082P08U = N3.frac (89767054625437000271) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89767054625437000271 : Int) * (89767054625437000271 : Int) * (6168039388562555137569341322486025000000 : Int) = (8058124096126190345021184575986854073441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082P08U * q11EdgeS002G014082P08U) = N3.frac (8058124096126190345021184575986854073441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08U ^ 2) = (q11EdgeS002G014082P08U * q11EdgeS002G014082P08U) := pow_two q11EdgeS002G014082P08U
  have hBridge8 : (q11EdgeS002G014082P08U ^ 2) = N3.frac (8058124096126190345021184575986854073441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8058124096126190345021184575986854073441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (8226863841661751496935247075986854073441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P08U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P08LogArgument = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8226863841661751496935247075986854073441 : Int) * 6168039388562555137569341322486025000000 = (8226863841661751496935247075986854073441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P08U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P08AtanArgument_exact : q11EdgeS002G014082P08U / q11EdgeS002G014082Y = q11EdgeS002G014082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P08U = N3.frac (89767054625437000271) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89767054625437000271 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (89767054625437000271 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P08U / q11EdgeS002G014082Y) = N3.frac (89767054625437000271) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P08AtanArgument = N3.frac (89767054625437000271) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89767054625437000271 : Int) * 12989986356250000000 = (89767054625437000271 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P08U / q11EdgeS002G014082Y) = q11EdgeS002G014082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P08LogK : Int := 1
def q11EdgeS002G014082P08LogDown : Rat := ((183314581105 : Rat) / 274877906944)
def q11EdgeS002G014082P08LogUp : Rat := ((733258324421 : Rat) / 1099511627776)
def q11EdgeS002G014082P08LogY : Rat := ((-91563325839 : Rat) / 458192488049)
theorem q11EdgeS002G014082P08LogK_exact : logRed q11EdgeS002G014082P08LogArgument = q11EdgeS002G014082P08LogK := by
  have hBridge1 : q11EdgeS002G014082P08LogArgument = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2054602332841883387880837542108476663839 : Int) * 8226863841661751496935247075986854073441 + (2740406241956563811265410593487152288207 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P08LogArgument.num = (8226863841661751496935247075986854073441 : Int) ∧ q11EdgeS002G014082P08LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (-2054602332841883387880837542108476663839) (2740406241956563811265410593487152288207) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8226863841661751496935247075986854073441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8226863841661751496935247075986854073441 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8226863841661751496935247075986854073441 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8226863841661751496935247075986854073441 : Int) * 1 * (6168039388562555137569341322486025000000 : Int) = (8226863841661751496935247075986854073441 : Int) * 6168039388562555137569341322486025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P08LogArgument / pow2z (0 : Int)) = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt41 : (4 : Int) * 6168039388562555137569341322486025000000 < (8226863841661751496935247075986854073441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8433970735033940528375938016462220322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8226863841661751496935247075986854073441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G014082P08LogDown_exact : rdn (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK) = q11EdgeS002G014082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogArgument = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12336078777125110275138682644972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8226863841661751496935247075986854073441 : Int) * 1 * (12336078777125110275138682644972050000000 : Int) = (8226863841661751496935247075986854073441 : Int) * 6168039388562555137569341322486025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK) = N3.frac (8226863841661751496935247075986854073441) (12336078777125110275138682644972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12336078777125110275138682644972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733258324420 : Int) * 12336078777125110275138682644972050000000 ≤ (8226863841661751496935247075986854073441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9148128138562568408711163134029159497216 rfl
  have hInt18 : (8226863841661751496935247075986854073441 : Int) * 1099511627776 < ((733258324420 : Int)+1) * 12336078777125110275138682644972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3187950638562541866427519510942890502783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK)) = N3.frac (733258324420) 1099511627776 := root129_rdn_cert (733258324420 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P08LogDown = N3.frac (183314581105) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733258324420 : Int) * 274877906944 = (183314581105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK)) = q11EdgeS002G014082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P08LogUp_exact : rup (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK) = q11EdgeS002G014082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogArgument = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12336078777125110275138682644972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8226863841661751496935247075986854073441 : Int) * 1 * (12336078777125110275138682644972050000000 : Int) = (8226863841661751496935247075986854073441 : Int) * 6168039388562555137569341322486025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK) = N3.frac (8226863841661751496935247075986854073441) (12336078777125110275138682644972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12336078777125110275138682644972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733258324421 : Int)-1) * 12336078777125110275138682644972050000000 < (8226863841661751496935247075986854073441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9148128138562568408711163134029159497215 rfl
  have hInt18 : (8226863841661751496935247075986854073441 : Int) * 1099511627776 ≤ (733258324421 : Int) * 12336078777125110275138682644972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3187950638562541866427519510942890502784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK)) = N3.frac (733258324421) 1099511627776 := root129_rup_cert (733258324421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P08LogUp = N3.frac (733258324421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733258324421 : Int) * 1099511627776 = (733258324421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P08LogArgument / pow2z q11EdgeS002G014082P08LogK)) = q11EdgeS002G014082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P08LogY_exact : logCoordinate q11EdgeS002G014082P08LogDown = q11EdgeS002G014082P08LogY := by
  have hBridge1 : q11EdgeS002G014082P08LogDown = N3.frac (183314581105) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183314581105 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91563325839 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P08LogDown - (1 : Rat)) = N3.frac (-91563325839) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183314581105 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458192488049 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P08LogDown + (1 : Rat)) = N3.frac (458192488049) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91563325839 : Int) * 274877906944 * (458192488049 : Int) = (-91563325839 : Int) * 274877906944 * (458192488049 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P08LogDown - (1 : Rat)) / (q11EdgeS002G014082P08LogDown + (1 : Rat))) = N3.frac (-91563325839) (458192488049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P08LogDown = ((q11EdgeS002G014082P08LogDown - (1 : Rat)) / (q11EdgeS002G014082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P08LogDown = N3.frac (-91563325839) (458192488049) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt23 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91563325839 : Int) * 458192488049 = (-91563325839 : Int) * 458192488049 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P08LogDown = q11EdgeS002G014082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P08LogH0 : Rat := ((159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892 : Rat) / 157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385)
def q11EdgeS002G014082P08LogH1 : Rat := ((766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601 : Rat) / 2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155)
def q11EdgeS002G014082P08LogH2 : Rat := ((733464908848024890075922444064719273038011147451038726191670868103233632 : Rat) / 3562447871126732266327345094111852718544493147830397600575630845668292385)
def q11EdgeS002G014082P08LogH3 : Rat := ((500375198500473407204467452569047735072922433911 : Rat) / 3393771390339955991872503998211473779328551185677)
def q11EdgeS002G014082P08LogH4 : Rat := ((2384798500898153051575700 : Rat) / 20784095254348767774813699)
def q11EdgeS002G014082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P08LogP1 : Rat := ((8383842638698885053921 : Rat) / 209940356104533007826401)
def q11EdgeS002G014082P08LogP2 : Rat := ((70288817390465483672736058085790159077474241 : Rat) / 44074953121298129764577974002746412718552612801)
def q11EdgeS002G014082P08LogP3 : Rat := ((589290384261904220614756193967601682667419730413239510537773548961 : Rat) / 9253111353575927964486610634056760307907774409949084676819820378359201)
def q11EdgeS002G014082P08LogP4 : Rat := ((4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081 : Rat) / 1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601)
def q11EdgeS002G014082P08LogP5 : Rat := ((41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601 : Rat) / 407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001)
def q11EdgeS002G014082P08LogP6 : Rat := ((347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521 : Rat) / 85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401)
theorem q11EdgeS002G014082P08LogH6_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 6 0 = q11EdgeS002G014082P08LogH6 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P08LogH5_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 5 1 = q11EdgeS002G014082P08LogH5 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8383842638698885053921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 209940356104533007826401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH6)) = q11EdgeS002G014082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 5 0 q11EdgeS002G014082P08LogH6 q11EdgeS002G014082P08LogH5 q11EdgeS002G014082P08LogH6_exact hBridge32
theorem q11EdgeS002G014082P08LogH4_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 4 2 = q11EdgeS002G014082P08LogH4 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH4 = N3.frac (2384798500898153051575700) (20784095254348767774813699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2309343917149863086090411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8383842638698885053921 : Int) * (1 : Int) * (2309343917149863086090411 : Int) = (8383842638698885053921 : Int) * 209940356104533007826401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH5) = N3.frac (8383842638698885053921) (2309343917149863086090411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2309343917149863086090411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20784095254348767774813699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2309343917149863086090411 + (8383842638698885053921 : Int) * 9) * (20784095254348767774813699 : Int) = (2384798500898153051575700 : Int) * 9 * 2309343917149863086090411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH5)) = N3.frac (2384798500898153051575700) (20784095254348767774813699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20784095254348767774813699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20784095254348767774813699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2384798500898153051575700 : Int) * 20784095254348767774813699 = (2384798500898153051575700 : Int) * 20784095254348767774813699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH5)) = q11EdgeS002G014082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 4 1 q11EdgeS002G014082P08LogH5 q11EdgeS002G014082P08LogH4 q11EdgeS002G014082P08LogH5_exact hBridge32
theorem q11EdgeS002G014082P08LogH3_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 3 3 = q11EdgeS002G014082P08LogH3 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH3 = N3.frac (500375198500473407204467452569047735072922433911) (3393771390339955991872503998211473779328551185677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P08LogH4 = N3.frac (2384798500898153051575700) (20784095254348767774813699) := rfl
  have hInt19 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20784095254348767774813699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (484824484334279427410357714030210539904078740811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8383842638698885053921 : Int) * (2384798500898153051575700 : Int) * (484824484334279427410357714030210539904078740811 : Int) = (2221530595170568542015676934119599309834813300 : Int) * 209940356104533007826401 * 20784095254348767774813699 := rfl
  have hBridge23 : ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH4) = N3.frac (2221530595170568542015676934119599309834813300) (484824484334279427410357714030210539904078740811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (484824484334279427410357714030210539904078740811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3393771390339955991872503998211473779328551185677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 484824484334279427410357714030210539904078740811 + (2221530595170568542015676934119599309834813300 : Int) * 7) * (3393771390339955991872503998211473779328551185677 : Int) = (500375198500473407204467452569047735072922433911 : Int) * 7 * 484824484334279427410357714030210539904078740811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH4)) = N3.frac (500375198500473407204467452569047735072922433911) (3393771390339955991872503998211473779328551185677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3393771390339955991872503998211473779328551185677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3393771390339955991872503998211473779328551185677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (500375198500473407204467452569047735072922433911 : Int) * 3393771390339955991872503998211473779328551185677 = (500375198500473407204467452569047735072922433911 : Int) * 3393771390339955991872503998211473779328551185677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH4)) = q11EdgeS002G014082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 3 2 q11EdgeS002G014082P08LogH4 q11EdgeS002G014082P08LogH3 q11EdgeS002G014082P08LogH4_exact hBridge32
theorem q11EdgeS002G014082P08LogH2_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 2 4 = q11EdgeS002G014082P08LogH2 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH2 = N3.frac (733464908848024890075922444064719273038011147451038726191670868103233632) (3562447871126732266327345094111852718544493147830397600575630845668292385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P08LogH3 = N3.frac (500375198500473407204467452569047735072922433911) (3393771390339955991872503998211473779328551185677) := rfl
  have hInt19 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3393771390339955991872503998211473779328551185677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (712489574225346453265469018822370543708898629566079520115126169133658477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8383842638698885053921 : Int) * (500375198500473407204467452569047735072922433911 : Int) * (712489574225346453265469018822370543708898629566079520115126169133658477 : Int) = (4195066924535687362090685048469745865822503576991841215308939793915031 : Int) * 209940356104533007826401 * 3393771390339955991872503998211473779328551185677 := rfl
  have hBridge23 : ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH3) = N3.frac (4195066924535687362090685048469745865822503576991841215308939793915031) (712489574225346453265469018822370543708898629566079520115126169133658477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (712489574225346453265469018822370543708898629566079520115126169133658477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3562447871126732266327345094111852718544493147830397600575630845668292385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 712489574225346453265469018822370543708898629566079520115126169133658477 + (4195066924535687362090685048469745865822503576991841215308939793915031 : Int) * 5) * (3562447871126732266327345094111852718544493147830397600575630845668292385 : Int) = (733464908848024890075922444064719273038011147451038726191670868103233632 : Int) * 5 * 712489574225346453265469018822370543708898629566079520115126169133658477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH3)) = N3.frac (733464908848024890075922444064719273038011147451038726191670868103233632) (3562447871126732266327345094111852718544493147830397600575630845668292385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3562447871126732266327345094111852718544493147830397600575630845668292385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3562447871126732266327345094111852718544493147830397600575630845668292385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (733464908848024890075922444064719273038011147451038726191670868103233632 : Int) * 3562447871126732266327345094111852718544493147830397600575630845668292385 = (733464908848024890075922444064719273038011147451038726191670868103233632 : Int) * 3562447871126732266327345094111852718544493147830397600575630845668292385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH3)) = q11EdgeS002G014082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 2 3 q11EdgeS002G014082P08LogH3 q11EdgeS002G014082P08LogH2 q11EdgeS002G014082P08LogH3_exact hBridge32
theorem q11EdgeS002G014082P08LogH1_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 1 5 = q11EdgeS002G014082P08LogH1 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH1 = N3.frac (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601) (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P08LogH2 = N3.frac (733464908848024890075922444064719273038011147451038726191670868103233632) (3562447871126732266327345094111852718544493147830397600575630845668292385) := rfl
  have hInt19 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3562447871126732266327345094111852718544493147830397600575630845668292385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (747901574668181684303085926622820764190192965424784030377888413718126391951950494050374190256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8383842638698885053921 : Int) * (733464908848024890075922444064719273038011147451038726191670868103233632 : Int) * (747901574668181684303085926622820764190192965424784030377888413718126391951950494050374190256385 : Int) = (6149254376789462197873194869026024627900427088270221832303855866328289359272614531894780671072 : Int) * 209940356104533007826401 * 3562447871126732266327345094111852718544493147830397600575630845668292385 := rfl
  have hBridge23 : ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH2) = N3.frac (6149254376789462197873194869026024627900427088270221832303855866328289359272614531894780671072) (747901574668181684303085926622820764190192965424784030377888413718126391951950494050374190256385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (747901574668181684303085926622820764190192965424784030377888413718126391951950494050374190256385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 747901574668181684303085926622820764190192965424784030377888413718126391951950494050374190256385 + (6149254376789462197873194869026024627900427088270221832303855866328289359272614531894780671072 : Int) * 3) * (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 : Int) = (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601 : Int) * 3 * 747901574668181684303085926622820764190192965424784030377888413718126391951950494050374190256385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH2)) = N3.frac (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601) (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601 : Int) * 2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 = (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601 : Int) * 2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH2)) = q11EdgeS002G014082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 1 4 q11EdgeS002G014082P08LogH2 q11EdgeS002G014082P08LogH1 q11EdgeS002G014082P08LogH2_exact hBridge32
theorem q11EdgeS002G014082P08LogH0_exact : hsum (q11EdgeS002G014082P08LogY ^ 2) 0 6 = q11EdgeS002G014082P08LogH0 := by
  have hBridge1 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt2 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge6 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge8 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P08LogH0 = N3.frac (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892) (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P08LogH1 = N3.frac (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601) (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155) := rfl
  have hInt19 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8383842638698885053921 : Int) * (766349337798550070896705511229898838073894246689594695874799981317111260029768337646058532269601 : Int) * (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) = (2141650751458046412410461622837692034369246033524587730197966619288031987345125344661755657402161308861933404464718507 : Int) * 209940356104533007826401 * 2243704724004545052909257779868462292570578896274352091133665241154379175855851482151122570769155 := rfl
  have hBridge23 : ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH1) = N3.frac (2141650751458046412410461622837692034369246033524587730197966619288031987345125344661755657402161308861933404464718507) (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 + (2141650751458046412410461622837692034369246033524587730197966619288031987345125344661755657402161308861933404464718507 : Int) * 1) * (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) = (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892 : Int) * 1 * 157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH1)) = N3.frac (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892) (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892 : Int) * 157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 = (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892 : Int) * 157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P08LogY ^ 2) * q11EdgeS002G014082P08LogH1)) = q11EdgeS002G014082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 0 5 q11EdgeS002G014082P08LogH1 q11EdgeS002G014082P08LogH0 q11EdgeS002G014082P08LogH1_exact hBridge32
theorem q11EdgeS002G014082P08LogP0_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P08LogP0 := by
  have hBridge1 : q11EdgeS002G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P08LogP1_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P08LogP1 := by
  have hBridge1 : q11EdgeS002G014082P08LogP1 = N3.frac (8383842638698885053921) (209940356104533007826401) := rfl
  have hBridge2 : q11EdgeS002G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt4 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge8 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge10 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8383842638698885053921 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 1 * 209940356104533007826401 := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogP0 * (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8383842638698885053921 : Int) * 209940356104533007826401 = (8383842638698885053921 : Int) * 209940356104533007826401 := rfl
  have hBridge19 : (q11EdgeS002G014082P08LogP0 * (q11EdgeS002G014082P08LogY ^ 2)) = q11EdgeS002G014082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 0 q11EdgeS002G014082P08LogP0 q11EdgeS002G014082P08LogP1 q11EdgeS002G014082P08LogP0_exact hBridge19
theorem q11EdgeS002G014082P08LogP2_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P08LogP2 := by
  have hBridge1 : q11EdgeS002G014082P08LogP2 = N3.frac (70288817390465483672736058085790159077474241) (44074953121298129764577974002746412718552612801) := rfl
  have hBridge2 : q11EdgeS002G014082P08LogP1 = N3.frac (8383842638698885053921) (209940356104533007826401) := rfl
  have hBridge3 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt4 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge8 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge10 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge9.trans hBridge8
  have hInt11 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44074953121298129764577974002746412718552612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8383842638698885053921 : Int) * (8383842638698885053921 : Int) * (44074953121298129764577974002746412718552612801 : Int) = (70288817390465483672736058085790159077474241 : Int) * 209940356104533007826401 * 209940356104533007826401 := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogP1 * (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (70288817390465483672736058085790159077474241) (44074953121298129764577974002746412718552612801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44074953121298129764577974002746412718552612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44074953121298129764577974002746412718552612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70288817390465483672736058085790159077474241 : Int) * 44074953121298129764577974002746412718552612801 = (70288817390465483672736058085790159077474241 : Int) * 44074953121298129764577974002746412718552612801 := rfl
  have hBridge19 : (q11EdgeS002G014082P08LogP1 * (q11EdgeS002G014082P08LogY ^ 2)) = q11EdgeS002G014082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 1 q11EdgeS002G014082P08LogP1 q11EdgeS002G014082P08LogP2 q11EdgeS002G014082P08LogP1_exact hBridge19
theorem q11EdgeS002G014082P08LogP3_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P08LogP3 := by
  have hBridge1 : q11EdgeS002G014082P08LogP3 = N3.frac (589290384261904220614756193967601682667419730413239510537773548961) (9253111353575927964486610634056760307907774409949084676819820378359201) := rfl
  have hBridge2 : q11EdgeS002G014082P08LogP2 = N3.frac (70288817390465483672736058085790159077474241) (44074953121298129764577974002746412718552612801) := rfl
  have hBridge3 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt4 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge8 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge10 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge9.trans hBridge8
  have hInt11 : (44074953121298129764577974002746412718552612801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9253111353575927964486610634056760307907774409949084676819820378359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70288817390465483672736058085790159077474241 : Int) * (8383842638698885053921 : Int) * (9253111353575927964486610634056760307907774409949084676819820378359201 : Int) = (589290384261904220614756193967601682667419730413239510537773548961 : Int) * 44074953121298129764577974002746412718552612801 * 209940356104533007826401 := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogP2 * (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (589290384261904220614756193967601682667419730413239510537773548961) (9253111353575927964486610634056760307907774409949084676819820378359201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9253111353575927964486610634056760307907774409949084676819820378359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9253111353575927964486610634056760307907774409949084676819820378359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589290384261904220614756193967601682667419730413239510537773548961 : Int) * 9253111353575927964486610634056760307907774409949084676819820378359201 = (589290384261904220614756193967601682667419730413239510537773548961 : Int) * 9253111353575927964486610634056760307907774409949084676819820378359201 := rfl
  have hBridge19 : (q11EdgeS002G014082P08LogP2 * (q11EdgeS002G014082P08LogY ^ 2)) = q11EdgeS002G014082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 2 q11EdgeS002G014082P08LogP2 q11EdgeS002G014082P08LogP3 q11EdgeS002G014082P08LogP2_exact hBridge19
theorem q11EdgeS002G014082P08LogP4_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P08LogP4 := by
  have hBridge1 : q11EdgeS002G014082P08LogP4 = N3.frac (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081) (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601) := rfl
  have hBridge2 : q11EdgeS002G014082P08LogP3 = N3.frac (589290384261904220614756193967601682667419730413239510537773548961) (9253111353575927964486610634056760307907774409949084676819820378359201) := rfl
  have hBridge3 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt4 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge8 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge10 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge9.trans hBridge8
  have hInt11 : (9253111353575927964486610634056760307907774409949084676819820378359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (589290384261904220614756193967601682667419730413239510537773548961 : Int) * (8383842638698885053921 : Int) * (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 : Int) = (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081 : Int) * 9253111353575927964486610634056760307907774409949084676819820378359201 * 209940356104533007826401 := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogP3 * (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081) (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081 : Int) * 1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 = (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081 : Int) * 1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 := rfl
  have hBridge19 : (q11EdgeS002G014082P08LogP3 * (q11EdgeS002G014082P08LogY ^ 2)) = q11EdgeS002G014082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 3 q11EdgeS002G014082P08LogP3 q11EdgeS002G014082P08LogP4 q11EdgeS002G014082P08LogP3_exact hBridge19
theorem q11EdgeS002G014082P08LogP5_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P08LogP5 := by
  have hBridge1 : q11EdgeS002G014082P08LogP5 = N3.frac (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601) (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001) := rfl
  have hBridge2 : q11EdgeS002G014082P08LogP4 = N3.frac (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081) (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601) := rfl
  have hBridge3 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt4 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge8 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge10 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge9.trans hBridge8
  have hInt11 : (1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4940517850150203005842159291970658740136975146199052737552632368302291913590896018526081 : Int) * (8383842638698885053921 : Int) * (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 : Int) = (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601 : Int) * 1942601492644627751436586822396937049844657053051387091890619256410717901173897387143829065601 * 209940356104533007826401 := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogP4 * (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601) (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601 : Int) * 407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 = (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601 : Int) * 407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 := rfl
  have hBridge19 : (q11EdgeS002G014082P08LogP4 * (q11EdgeS002G014082P08LogY ^ 2)) = q11EdgeS002G014082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 4 q11EdgeS002G014082P08LogP4 q11EdgeS002G014082P08LogP5 q11EdgeS002G014082P08LogP4_exact hBridge19
theorem q11EdgeS002G014082P08LogP6_exact : (q11EdgeS002G014082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P08LogP6 := by
  have hBridge1 : q11EdgeS002G014082P08LogP6 = N3.frac (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521) (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401) := rfl
  have hBridge2 : q11EdgeS002G014082P08LogP5 = N3.frac (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601) (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001) := rfl
  have hBridge3 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hInt4 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge8 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge10 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge9.trans hBridge8
  have hInt11 : (407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41420524209342220748835145795698593565291719207000421778281544849195268752582402944001251439483982334629813601 : Int) * (8383842638698885053921 : Int) * (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 : Int) = (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521 : Int) * 407830449135010508658275686295249746330650610441141151933215771286352488478236848719955305271018862310320275848732001 * 209940356104533007826401 := rfl
  have hBridge15 : (q11EdgeS002G014082P08LogP5 * (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521) (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521 : Int) * 85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 = (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521 : Int) * 85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 := rfl
  have hBridge19 : (q11EdgeS002G014082P08LogP5 * (q11EdgeS002G014082P08LogY ^ 2)) = q11EdgeS002G014082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08LogY ^ 2) 5 q11EdgeS002G014082P08LogP5 q11EdgeS002G014082P08LogP6 q11EdgeS002G014082P08LogP5_exact hBridge19
def q11EdgeS002G014082P08LogPositive : QI := ⟨((316685576675 : Rat) / 1099511627776), ((158342790195 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082P08LogPositive_exact : logPos q11EdgeS002G014082P08LogArgument q11EdgeS002G014082P08LogK = q11EdgeS002G014082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P08LogArgument q11EdgeS002G014082P08LogK q11EdgeS002G014082P08LogDown q11EdgeS002G014082P08LogUp q11EdgeS002G014082P08LogY q11EdgeS002G014082P08LogH0 q11EdgeS002G014082P08LogP6 q11EdgeS002G014082P08LogPositive
    q11EdgeS002G014082P08LogDown_exact q11EdgeS002G014082P08LogUp_exact q11EdgeS002G014082P08LogY_exact q11EdgeS002G014082P08LogH0_exact q11EdgeS002G014082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P08LogDown = N3.frac (183314581105) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G014082P08LogUp = N3.frac (733258324421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P08LogY = N3.frac (-91563325839) (458192488049) := rfl
  have hBridge7 : q11EdgeS002G014082P08LogH0 = N3.frac (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892) (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385) := rfl
  have hBridge8 : q11EdgeS002G014082P08LogP6 = N3.frac (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521) (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183314581105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183314581104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458192488049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458192488048 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91563325839 : Int) * 1 < (0 : Int) * 458192488049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91563325838 rfl
  have hBridge16 : q11EdgeS002G014082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082P08LogY) = N3.frac (91563325839) (458192488049) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91563325839) (458192488049))
  have hInt18 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91563325839 : Int) * (159156373668437092245846600846508844371669731053363931224486038564533740051466312101844548186744423298335239606226538892 : Int) * (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) = (-14572886901556745227180152607719462542798536804932658331757601404390722669441734564712861318548616251081612650321058633817402030388 : Int) * 458192488049 * 157014722916979045833436139223671152337300485019839343494288071945245708064121186757182792529342261989473306201761820385 := rfl
  have hBridge22 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0) = N3.frac (-14572886901556745227180152607719462542798536804932658331757601404390722669441734564712861318548616251081612650321058633817402030388) (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14572886901556745227180152607719462542798536804932658331757601404390722669441734564712861318548616251081612650321058633817402030388 : Int) * (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) = (-29145773803113490454360305215438925085597073609865316663515202808781445338883469129425722637097232502163225300642117267634804060776 : Int) * 1 * 71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) = N3.frac (-29145773803113490454360305215438925085597073609865316663515202808781445338883469129425722637097232502163225300642117267634804060776) (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39230472772703459073038635395066936547862181209212302879215999476884687915789428394749670466484316895926406831377601272368768051544933719842297978249649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91563325839 : Int) * (347263156983542733543174607994915841596691860409716451000819879210376614334418437626021057233218751570883457076409688182109064179521 : Int) * (39230472772703459073038635395066936547862181209212302879215999476884687915789428394749670466484316895926406831377601272368768051544933719842297978249649 : Int) = (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * 458192488049 * 85620069721675741782734168369239965142705314097641300676303483490863816223755072561961495778490815420745957047993002838180775483324981358401 := rfl
  have hBridge32 : ((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) = N3.frac (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119) (39230472772703459073038635395066936547862181209212302879215999476884687915789428394749670466484316895926406831377601272368768051544933719842297978249649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458192488049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91563325839 : Int) * (-91563325839 : Int) * (209940356104533007826401 : Int) = (8383842638698885053921 : Int) * 458192488049 * 458192488049 := rfl
  have hBridge37 : (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) = N3.frac (8383842638698885053921) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082P08LogY ^ 2) = (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogY) := pow_two q11EdgeS002G014082P08LogY
  have hBridge39 : (q11EdgeS002G014082P08LogY ^ 2) = N3.frac (8383842638698885053921) (209940356104533007826401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 209940356104533007826401 - (8383842638698885053921 : Int) * 1) * (209940356104533007826401 : Int) = (201556513465834122772480 : Int) * 1 * 209940356104533007826401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2)) = N3.frac (201556513465834122772480) (209940356104533007826401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39230472772703459073038635395066936547862181209212302879215999476884687915789428394749670466484316895926406831377601272368768051544933719842297978249649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (209940356104533007826401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37663827290763146609431762223163096858719779145410773041353533907729727726119113747355629894635779647131669047109367056829248200095598650618489098731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201556513465834122772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * 209940356104533007826401 * (37663827290763146609431762223163096858719779145410773041353533907729727726119113747355629894635779647131669047109367056829248200095598650618489098731520 : Int) = (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * 39230472772703459073038635395066936547862181209212302879215999476884687915789428394749670466484316895926406831377601272368768051544933719842297978249649 * (201556513465834122772480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))) = N3.frac (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119) (37663827290763146609431762223163096858719779145410773041353533907729727726119113747355629894635779647131669047109367056829248200095598650618489098731520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37663827290763146609431762223163096858719779145410773041353533907729727726119113747355629894635779647131669047109367056829248200095598650618489098731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * (18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 : Int) = (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * 1 * 37663827290763146609431762223163096858719779145410773041353533907729727726119113747355629894635779647131669047109367056829248200095598650618489098731520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2)))) = N3.frac (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119) (18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G014082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G014082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G014082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733258324421 : Int) * 274877906944 - (183314581105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G014082P08LogUp - q11EdgeS002G014082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733258324420 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183314581105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (733258324420 : Int) = (1 : Int) * 1099511627776 * (183314581105 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082P08LogUp - q11EdgeS002G014082P08LogDown) / q11EdgeS002G014082P08LogDown) = N3.frac (1) (733258324420) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29145773803113490454360305215438925085597073609865316663515202808781445338883469129425722637097232502163225300642117267634804060776 : Int) * 18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 - (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * 71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865) * (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 : Int) = (-587452057450275823930637719186673419944980548231954537344588436130692380926033639164761355286823176721354760334492935502960823919959800383688631527644611 : Int) * 71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 * 18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) = N3.frac (-587452057450275823930637719186673419944980548231954537344588436130692380926033639164761355286823176721354760334492935502960823919959800383688631527644611) (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-587452057450275823930637719186673419944980548231954537344588436130692380926033639164761355286823176721354760334492935502960823919959800383688631527644611 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520) * (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 : Int) = (39830313380599815378771688935144203375053025213553842570573272641044355757627128964070587082248112223627581747730810545043054671618229614373547853389883951575155592109 : Int) * 1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogK : Rat) * L2.lo)) = N3.frac (39830313380599815378771688935144203375053025213553842570573272641044355757627128964070587082248112223627581747730810545043054671618229614373547853389883951575155592109) (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (290011470138876228892624569118355845812142299419662952418422211089518903491117175854638350188695503282913851662742126337585211140736109609762366060232704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29145773803113490454360305215438925085597073609865316663515202808781445338883469129425722637097232502163225300642117267634804060776 : Int) * 18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 + (31796569594763931671994451606309573659500806839173971444586748256288335968207993516920663688520476364849595085382070599274839813704844513943119 : Int) * 71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865) * (290011470138876228892624569118355845812142299419662952418422211089518903491117175854638350188695503282913851662742126337585211140736109609762366060232704 : Int) = (-117490410510720821267398448339905574514661240933766056822359366732866629891525980012146070736208193737840280029531058470824390326326893814628515276080857 : Int) * 71942966553654967877220111465846644605214610899374641921906593304535246274538389788928173730909100858442374815655270469498597078865 * 18831913645381573304715881111581548429359889572705386520676766953864863863059556873677814947317889823565834523554683528414624100047799325309244549365760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) = N3.frac (-117490410510720821267398448339905574514661240933766056822359366732866629891525980012146070736208193737840280029531058470824390326326893814628515276080857) (290011470138876228892624569118355845812142299419662952418422211089518903491117175854638350188695503282913851662742126337585211140736109609762366060232704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (290011470138876228892624569118355845812142299419662952418422211089518903491117175854638350188695503282913851662742126337585211140736109609762366060232704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733258324420 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-117490410510720821267398448339905574514661240933766056822359366732866629891525980012146070736208193737840280029531058470824390326326893814628515276080857 : Int) * 733258324420 + (1 : Int) * 290011470138876228892624569118355845812142299419662952418422211089518903491117175854638350188695503282913851662742126337585211140736109609762366060232704) * (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 : Int) = (-587452052551626553130431154235204090671614774527833601968602086567332833270687490772868285062545308855170930435426328991985545772584670417324296010490429 : Int) * 290011470138876228892624569118355845812142299419662952418422211089518903491117175854638350188695503282913851662742126337585211140736109609762366060232704 * 733258324420 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogUp - q11EdgeS002G014082P08LogDown) / q11EdgeS002G014082P08LogDown)) = N3.frac (-587452052551626553130431154235204090671614774527833601968602086567332833270687490772868285062545308855170930435426328991985545772584670417324296010490429) (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-587452052551626553130431154235204090671614774527833601968602086567332833270687490772868285062545308855170930435426328991985545772584670417324296010490429 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520) * (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 : Int) = (39830313847771414843346180655550135841352930661486344802652498282338631271985483479846331018952123544262139629087057877367068134227410121847709151460587701045753033811 : Int) * 1450057350694381144463122845591779229060711497098314762092111055447594517455585879273191750943477516414569258313710631687926055703680548048811830301163520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogUp - q11EdgeS002G014082P08LogDown) / q11EdgeS002G014082P08LogDown)) + ((q11EdgeS002G014082P08LogK : Rat) * L2.hi)) = N3.frac (39830313847771414843346180655550135841352930661486344802652498282338631271985483479846331018952123544262139629087057877367068134227410121847709151460587701045753033811) (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316685576675 : Int) * 138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 ≤ (39830313380599815378771688935144203375053025213553842570573272641044355757627128964070587082248112223627581747730810545043054671618229614373547853389883951575155592109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72563510046068330509709126772972056009387580452828699484759196507237417298001686952494054668389964116420239464184207455425443852695869592522933568138484280235690819584 rfl
  have hInt115 : (39830313380599815378771688935144203375053025213553842570573272641044355757627128964070587082248112223627581747730810545043054671618229614373547853389883951575155592109 : Int) * 1099511627776 < ((316685576675 : Int)+1) * 138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65724735221263855661166693920213676742526586674619836633949514682756871857537432698651093698869778278462845625853198673260131222804670954734664383861515719764309180415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogK : Rat) * L2.lo))) = N3.frac (316685576675) 1099511627776 := root129_rdn_cert (316685576675 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316685580390 : Int)-1) * 138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 < (39830313847771414843346180655550135841352930661486344802652498282338631271985483479846331018952123544262139629087057877367068134227410121847709151460587701045753033811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130626365186118330588272553789695918251326812079148264453672191091221527451179789822202818125340902888739601975691508843957785338013100179904747758421575657222974734335 rfl
  have hInt119 : (39830313847771414843346180655550135841352930661486344802652498282338631271985483479846331018952123544262139629087057877367068134227410121847709151460587701045753033811 : Int) * 1099511627776 ≤ (316685580390 : Int) * 138288245267332186170875820693185732751914167127448536118708711189994289155539119651145148367259742394883085090037406128685575075500540547257597952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7661880081213855582603266903489814500587355048300271665036520098772761704359329828942330241918839506143483114345897284727789737487440367352850193578424342777025265664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogUp - q11EdgeS002G014082P08LogDown) / q11EdgeS002G014082P08LogDown)) + ((q11EdgeS002G014082P08LogK : Rat) * L2.hi))) = N3.frac (316685580390) 1099511627776 := root129_rup_cert (316685580390 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082P08LogPositive.lo = N3.frac (316685576675) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082P08LogPositive.hi = N3.frac (158342790195) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316685576675 : Int) * 1099511627776 = (316685576675 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogK : Rat) * L2.lo))) = q11EdgeS002G014082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316685580390 : Int) * 549755813888 = (158342790195 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082P08LogY * q11EdgeS002G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P08LogY) * q11EdgeS002G014082P08LogP6) / ((1 : Rat) - (q11EdgeS002G014082P08LogY ^ 2))))) + ((q11EdgeS002G014082P08LogUp - q11EdgeS002G014082P08LogDown) / q11EdgeS002G014082P08LogDown)) + ((q11EdgeS002G014082P08LogK : Rat) * L2.hi))) = q11EdgeS002G014082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082P08LogValue : QI := ⟨((316685576675 : Rat) / 1099511627776), ((158342790195 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082P08LogValue_exact : logI q11EdgeS002G014082P08LogArgument = q11EdgeS002G014082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P08LogArgument q11EdgeS002G014082P08LogK q11EdgeS002G014082P08LogPositive q11EdgeS002G014082P08LogValue q11EdgeS002G014082P08LogK_exact q11EdgeS002G014082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P08LogArgument = N3.frac (8226863841661751496935247075986854073441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (8226863841661751496935247075986854073441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8226863841661751496935247075986854073440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P08LogPositive.lo = N3.frac (316685576675) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P08LogPositive.hi = N3.frac (158342790195) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G014082P08LogValue.lo = N3.frac (316685576675) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P08LogValue.hi = N3.frac (158342790195) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316685576675 : Int) * 1099511627776 = (316685576675 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P08LogPositive.lo = q11EdgeS002G014082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158342790195 : Int) * 549755813888 = (158342790195 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G014082P08LogPositive.hi = q11EdgeS002G014082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P08AtanMagnitude : Rat := ((89767054625437000271 : Rat) / 12989986356250000000)
def q11EdgeS002G014082P08AtanReduced : Rat := ((12989986356250000000 : Rat) / 89767054625437000271)
def q11EdgeS002G014082P08AtanRatio : Rat := ((-37807109200437000271 : Rat) / 372058204857998001084)
def q11EdgeS002G014082P08AtanDown : Rat := ((-111728099625 : Rat) / 1099511627776)
def q11EdgeS002G014082P08AtanUp : Rat := ((-13966012453 : Rat) / 137438953472)
def q11EdgeS002G014082P08AtanIndex : Nat := 1
theorem q11EdgeS002G014082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P08AtanArgument = q11EdgeS002G014082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P08AtanArgument = N3.frac (89767054625437000271) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (89767054625437000271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89767054625437000271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P08AtanMagnitude = N3.frac (89767054625437000271) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89767054625437000271 : Int) * 12989986356250000000 = (89767054625437000271 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082P08AtanArgument = q11EdgeS002G014082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P08AtanMagnitude = q11EdgeS002G014082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P08AtanMagnitude = N3.frac (89767054625437000271) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (89767054625437000271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76777068269187000270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (89767054625437000271 : Int) = (12989986356250000000 : Int) * 1 * (89767054625437000271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P08AtanMagnitude) = N3.frac (12989986356250000000) (89767054625437000271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P08AtanReduced = N3.frac (12989986356250000000) (89767054625437000271) := rfl
  have hInt14 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 89767054625437000271 = (12989986356250000000 : Int) * 89767054625437000271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P08AtanMagnitude) = q11EdgeS002G014082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P08AtanIndex_exact : atIdx q11EdgeS002G014082P08AtanReduced = q11EdgeS002G014082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P08AtanReduced = N3.frac (12989986356250000000) (89767054625437000271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (89767054625437000271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89767054625437000270 rfl
  have hInt12 : (1 : Int) * 89767054625437000271 ≤ (12989986356250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14152836224562999729 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G014082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (89767054625437000271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89767054625437000270 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (12989986356250000000 : Int) * 8 < (3 : Int) * 89767054625437000271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165381273026311000812 rfl
  have hBridge25 : q11EdgeS002G014082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G014082P08AtanIndex]
theorem q11EdgeS002G014082P08AtanRatio_exact : (q11EdgeS002G014082P08AtanReduced - (q11EdgeS002G014082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P08AtanReduced * ((q11EdgeS002G014082P08AtanIndex : Rat) / 4)) = q11EdgeS002G014082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P08AtanReduced = N3.frac (12989986356250000000) (89767054625437000271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G014082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G014082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G014082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359068218501748001084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 4 - (1 : Int) * 89767054625437000271) * (359068218501748001084 : Int) = (-37807109200437000271 : Int) * 89767054625437000271 * 4 := rfl
  have hBridge16 : (q11EdgeS002G014082P08AtanReduced - ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-37807109200437000271) (359068218501748001084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (1 : Int) * (89767054625437000271 : Int) = (3247496589062500000 : Int) * 89767054625437000271 * 4 := rfl
  have hBridge22 : (q11EdgeS002G014082P08AtanReduced * ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3247496589062500000) (89767054625437000271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 89767054625437000271 + (3247496589062500000 : Int) * 1) * (89767054625437000271 : Int) = (93014551214499500271 : Int) * 1 * 89767054625437000271 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P08AtanReduced * ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93014551214499500271) (89767054625437000271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (359068218501748001084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89767054625437000271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372058204857998001084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93014551214499500271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-37807109200437000271 : Int) * 89767054625437000271 * (372058204857998001084 : Int) = (-37807109200437000271 : Int) * 359068218501748001084 * (93014551214499500271 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P08AtanReduced - ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P08AtanReduced * ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-37807109200437000271) (372058204857998001084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P08AtanRatio = N3.frac (-37807109200437000271) (372058204857998001084) := rfl
  have hInt35 : (372058204857998001084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (372058204857998001084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-37807109200437000271 : Int) * 372058204857998001084 = (-37807109200437000271 : Int) * 372058204857998001084 := rfl
  have hBridge38 : ((q11EdgeS002G014082P08AtanReduced - ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P08AtanReduced * ((q11EdgeS002G014082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P08AtanDown_exact : rdn q11EdgeS002G014082P08AtanRatio = q11EdgeS002G014082P08AtanDown := by
  have hBridge1 : q11EdgeS002G014082P08AtanRatio = N3.frac (-37807109200437000271) (372058204857998001084) := rfl
  have hInt2 : 0 < (372058204857998001084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111728099625 : Int) * 372058204857998001084 ≤ (-37807109200437000271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195587624658246866204 rfl
  have hInt4 : (-37807109200437000271 : Int) * 1099511627776 < ((-111728099625 : Int)+1) * 372058204857998001084 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176470580199751134879 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P08AtanRatio) = N3.frac (-111728099625) 1099511627776 := root129_rdn_cert (-111728099625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111728099625 : Int) * 1099511627776 = (-111728099625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P08AtanRatio) = q11EdgeS002G014082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P08AtanUp_exact : rup q11EdgeS002G014082P08AtanRatio = q11EdgeS002G014082P08AtanUp := by
  have hBridge1 : q11EdgeS002G014082P08AtanRatio = N3.frac (-37807109200437000271) (372058204857998001084) := rfl
  have hInt2 : 0 < (372058204857998001084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111728099624 : Int)-1) * 372058204857998001084 < (-37807109200437000271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195587624658246866203 rfl
  have hInt4 : (-37807109200437000271 : Int) * 1099511627776 ≤ (-111728099624 : Int) * 372058204857998001084 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176470580199751134880 rfl
  have hBridge5 : (rup q11EdgeS002G014082P08AtanRatio) = N3.frac (-111728099624) 1099511627776 := root129_rup_cert (-111728099624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P08AtanUp = N3.frac (-13966012453) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111728099624 : Int) * 137438953472 = (-13966012453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P08AtanRatio) = q11EdgeS002G014082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P08AtanH0 : Rat := ((198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G014082P08AtanH1 : Rat := ((163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G014082P08AtanH2 : Rat := ((135051785255655852183447165685392935634701162754488449344106868914594300877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G014082P08AtanH3 : Rat := ((15948495008285243042558439648654381806916667707111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G014082P08AtanH4 : Rat := ((13185835501548595595502311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P08AtanP1 : Rat := ((12483168245813925140625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082P08AtanP2 : Rat := ((155829489453297108964176793040791426025390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082P08AtanP3 : Rat := ((1945245734504794420288713389236318063391510496509713474273681640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082P08AtanP4 : Rat := ((24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082P08AtanP5 : Rat := ((303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082P08AtanP6 : Rat := ((3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082P08AtanH6_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 6 0 = q11EdgeS002G014082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P08AtanH5_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 5 1 = q11EdgeS002G014082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12483168245813925140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH6)) = q11EdgeS002G014082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P08AtanDown ^ 2) 5 0 q11EdgeS002G014082P08AtanH6 q11EdgeS002G014082P08AtanH5 q11EdgeS002G014082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68c38b1a2efa023f : q11EdgeS002G014082P08AtanH4 = N3.frac (13185835501548595595502311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanH4_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 4 2 = q11EdgeS002G014082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH4 = N3.frac (13185835501548595595502311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68c38b1a2efa023f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12483168245813925140625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12483168245813925140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH5) = N3.frac (-12483168245813925140625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12483168245813925140625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185835501548595595502311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH5)) = N3.frac (13185835501548595595502311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185835501548595595502311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185835501548595595502311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH5)) = q11EdgeS002G014082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P08AtanDown ^ 2) 4 1 q11EdgeS002G014082P08AtanH5 q11EdgeS002G014082P08AtanH4 q11EdgeS002G014082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aefc67c8515633f5 : q11EdgeS002G014082P08AtanH3 = N3.frac (15948495008285243042558439648654381806916667707111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanH3_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 3 3 = q11EdgeS002G014082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH3 = N3.frac (15948495008285243042558439648654381806916667707111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aefc67c8515633f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P08AtanH4 = N3.frac (13185835501548595595502311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68c38b1a2efa023f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12483168245813925140625 : Int) * (13185835501548595595502311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18289000336384151097441930174961629899798609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH4) = N3.frac (-18289000336384151097441930174961629899798609375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18289000336384151097441930174961629899798609375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15948495008285243042558439648654381806916667707111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH4)) = N3.frac (15948495008285243042558439648654381806916667707111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15948495008285243042558439648654381806916667707111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15948495008285243042558439648654381806916667707111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH4)) = q11EdgeS002G014082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P08AtanDown ^ 2) 3 2 q11EdgeS002G014082P08AtanH4 q11EdgeS002G014082P08AtanH3 q11EdgeS002G014082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ffcd031b84fa4af8 : q11EdgeS002G014082P08AtanH2 = N3.frac (135051785255655852183447165685392935634701162754488449344106868914594300877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanH2_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 2 4 = q11EdgeS002G014082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH2 = N3.frac (135051785255655852183447165685392935634701162754488449344106868914594300877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffcd031b84fa4af8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P08AtanH3 = N3.frac (15948495008285243042558439648654381806916667707111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aefc67c8515633f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12483168245813925140625 : Int) * (15948495008285243042558439648654381806916667707111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-199087746455948238893348374362358016803019460986842086251361716987484375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH3) = N3.frac (-199087746455948238893348374362358016803019460986842086251361716987484375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-199087746455948238893348374362358016803019460986842086251361716987484375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135051785255655852183447165685392935634701162754488449344106868914594300877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH3)) = N3.frac (135051785255655852183447165685392935634701162754488449344106868914594300877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135051785255655852183447165685392935634701162754488449344106868914594300877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135051785255655852183447165685392935634701162754488449344106868914594300877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH3)) = q11EdgeS002G014082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P08AtanDown ^ 2) 2 3 q11EdgeS002G014082P08AtanH3 q11EdgeS002G014082P08AtanH2 q11EdgeS002G014082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_628d8fdc7144763e : q11EdgeS002G014082P08AtanH1 = N3.frac (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanH1_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 1 5 = q11EdgeS002G014082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH1 = N3.frac (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_628d8fdc7144763e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P08AtanH2 = N3.frac (135051785255655852183447165685392935634701162754488449344106868914594300877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffcd031b84fa4af8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12483168245813925140625 : Int) * (135051785255655852183447165685392935634701162754488449344106868914594300877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-337174831448776876786137712876833440418034318921252531919288793480676313212416331664227157165625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH2) = N3.frac (-337174831448776876786137712876833440418034318921252531919288793480676313212416331664227157165625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-337174831448776876786137712876833440418034318921252531919288793480676313212416331664227157165625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH2)) = N3.frac (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH2)) = q11EdgeS002G014082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P08AtanDown ^ 2) 1 4 q11EdgeS002G014082P08AtanH2 q11EdgeS002G014082P08AtanH1 q11EdgeS002G014082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_afc0c20f74f67c65 : q11EdgeS002G014082P08AtanH0 = N3.frac (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanH0_exact : hsum (-q11EdgeS002G014082P08AtanDown ^ 2) 0 6 = q11EdgeS002G014082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge8 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (-12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P08AtanH0 = N3.frac (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afc0c20f74f67c65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P08AtanH1 = N3.frac (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_628d8fdc7144763e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12483168245813925140625 : Int) * (163459477271563745714058258236425012503154145264698505690164337421868889945472073356775399222619477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-680164052051242523338577804113639009092542193769099542223677558276077755512057117953596741687308291204572979499362984375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH1) = N3.frac (-680164052051242523338577804113639009092542193769099542223677558276077755512057117953596741687308291204572979499362984375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-680164052051242523338577804113639009092542193769099542223677558276077755512057117953596741687308291204572979499362984375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH1)) = N3.frac (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P08AtanDown ^ 2)) * q11EdgeS002G014082P08AtanH1)) = q11EdgeS002G014082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P08AtanDown ^ 2) 0 5 q11EdgeS002G014082P08AtanH1 q11EdgeS002G014082P08AtanH0 q11EdgeS002G014082P08AtanH1_exact hBridge33
theorem q11EdgeS002G014082P08AtanP0_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01626e5f92dd8346 : q11EdgeS002G014082P08AtanP1 = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanP1_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP1 = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01626e5f92dd8346
  have hBridge2 : q11EdgeS002G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge10 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12483168245813925140625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08AtanP0 * (q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12483168245813925140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12483168245813925140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P08AtanP0 * (q11EdgeS002G014082P08AtanDown ^ 2)) = q11EdgeS002G014082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08AtanDown ^ 2) 0 q11EdgeS002G014082P08AtanP0 q11EdgeS002G014082P08AtanP1 q11EdgeS002G014082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ec6995cbe02d65e : q11EdgeS002G014082P08AtanP2 = N3.frac (155829489453297108964176793040791426025390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanP2_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP2 = N3.frac (155829489453297108964176793040791426025390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ec6995cbe02d65e
  have hBridge2 : q11EdgeS002G014082P08AtanP1 = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01626e5f92dd8346
  have hBridge3 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge10 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12483168245813925140625 : Int) * (12483168245813925140625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (155829489453297108964176793040791426025390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08AtanP1 * (q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (155829489453297108964176793040791426025390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155829489453297108964176793040791426025390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (155829489453297108964176793040791426025390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P08AtanP1 * (q11EdgeS002G014082P08AtanDown ^ 2)) = q11EdgeS002G014082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08AtanDown ^ 2) 1 q11EdgeS002G014082P08AtanP1 q11EdgeS002G014082P08AtanP2 q11EdgeS002G014082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c2231843c3bccb4 : q11EdgeS002G014082P08AtanP3 = N3.frac (1945245734504794420288713389236318063391510496509713474273681640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanP3_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP3 = N3.frac (1945245734504794420288713389236318063391510496509713474273681640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9c2231843c3bccb4
  have hBridge2 : q11EdgeS002G014082P08AtanP2 = N3.frac (155829489453297108964176793040791426025390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ec6995cbe02d65e
  have hBridge3 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge10 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155829489453297108964176793040791426025390625 : Int) * (12483168245813925140625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1945245734504794420288713389236318063391510496509713474273681640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08AtanP2 * (q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (1945245734504794420288713389236318063391510496509713474273681640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1945245734504794420288713389236318063391510496509713474273681640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1945245734504794420288713389236318063391510496509713474273681640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P08AtanP2 * (q11EdgeS002G014082P08AtanDown ^ 2)) = q11EdgeS002G014082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08AtanDown ^ 2) 2 q11EdgeS002G014082P08AtanP2 q11EdgeS002G014082P08AtanP3 q11EdgeS002G014082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b84c10ed27413b2 : q11EdgeS002G014082P08AtanP4 = N3.frac (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanP4_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP4 = N3.frac (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b84c10ed27413b2
  have hBridge2 : q11EdgeS002G014082P08AtanP3 = N3.frac (1945245734504794420288713389236318063391510496509713474273681640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9c2231843c3bccb4
  have hBridge3 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge10 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1945245734504794420288713389236318063391510496509713474273681640625 : Int) * (12483168245813925140625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08AtanP3 * (q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P08AtanP3 * (q11EdgeS002G014082P08AtanDown ^ 2)) = q11EdgeS002G014082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08AtanDown ^ 2) 3 q11EdgeS002G014082P08AtanP3 q11EdgeS002G014082P08AtanP4 q11EdgeS002G014082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a36e2b4807fb686 : q11EdgeS002G014082P08AtanP5 = N3.frac (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanP5_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP5 = N3.frac (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a36e2b4807fb686
  have hBridge2 : q11EdgeS002G014082P08AtanP4 = N3.frac (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b84c10ed27413b2
  have hBridge3 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge10 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24282829783275234915608246925691336848083291373717401421404679206716165602207183837890625 : Int) * (12483168245813925140625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08AtanP4 * (q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P08AtanP4 * (q11EdgeS002G014082P08AtanDown ^ 2)) = q11EdgeS002G014082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08AtanDown ^ 2) 4 q11EdgeS002G014082P08AtanP4 q11EdgeS002G014082P08AtanP5 q11EdgeS002G014082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3aad66c74990f546 : q11EdgeS002G014082P08AtanP6 = N3.frac (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanP6_exact : (q11EdgeS002G014082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P08AtanP6 = N3.frac (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aad66c74990f546
  have hBridge2 : q11EdgeS002G014082P08AtanP5 = N3.frac (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a36e2b4807fb686
  have hBridge3 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111728099625 : Int) * (-111728099625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12483168245813925140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P08AtanDown ^ 2) = (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanDown) := pow_two q11EdgeS002G014082P08AtanDown
  have hBridge10 : (q11EdgeS002G014082P08AtanDown ^ 2) = N3.frac (12483168245813925140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303126649669086050239561356734675323199994777260891930220662540148617407581993487728270747698843479156494140625 : Int) * (12483168245813925140625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P08AtanP5 * (q11EdgeS002G014082P08AtanDown ^ 2)) = N3.frac (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P08AtanP5 * (q11EdgeS002G014082P08AtanDown ^ 2)) = q11EdgeS002G014082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P08AtanDown ^ 2) 5 q11EdgeS002G014082P08AtanP5 q11EdgeS002G014082P08AtanP6 q11EdgeS002G014082P08AtanP5_exact hBridge19
def q11EdgeS002G014082P08AtanSeries : QI := ⟨((-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125 : Rat) / (1001 * 2 ^ 520)), ((-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G014082P08AtanShifted : QI := ⟨((235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711 : Rat) / (477313995361328125 * 2 ^ 520)), ((235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G014082P08AtanPositive : QI := ⟨((2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G014082P08AtanValue : QI := ⟨((784548920147 : Rat) / 549755813888), ((196137230037 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_76fce7e9f1c39eca : q11EdgeS002G014082P08AtanSeries.lo = N3.frac (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35a848fed2cd7de4 : q11EdgeS002G014082P08AtanSeries.hi = N3.frac (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanSeries_exact : atser q11EdgeS002G014082P08AtanRatio = q11EdgeS002G014082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P08AtanRatio q11EdgeS002G014082P08AtanDown q11EdgeS002G014082P08AtanUp q11EdgeS002G014082P08AtanH0 q11EdgeS002G014082P08AtanP6 q11EdgeS002G014082P08AtanSeries
    q11EdgeS002G014082P08AtanDown_exact q11EdgeS002G014082P08AtanUp_exact q11EdgeS002G014082P08AtanH0_exact q11EdgeS002G014082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P08AtanDown = N3.frac (-111728099625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P08AtanUp = N3.frac (-13966012453) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G014082P08AtanH0 = N3.frac (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afc0c20f74f67c65
  have hBridge7 : q11EdgeS002G014082P08AtanP6 = N3.frac (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aad66c74990f546
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111728099625 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111728099624 rfl
  have hBridge11 : q11EdgeS002G014082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-111728099625 : Int) * (198153076560640718880167198440118275314294803854081110945737092895353789139784714868529095460883304729359971262402194005577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-22139266678967518592874939183974679261098708031628608326575991884069967852631109673883237554864705161301164531692809348673684861608625 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanH0) = N3.frac (-22139266678967518592874939183974679261098708031628608326575991884069967852631109673883237554864705161301164531692809348673684861608625) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G014082P08AtanDown) = N3.frac (111728099625) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111728099625) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111728099625 : Int) * (3783980967609097141482062944275876677173872990918287297788667480662038848252896471671843577153676722340522115700878202915191650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) = N3.frac (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) / (13 : Rat)) = N3.frac (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-22139266678967518592874939183974679261098708031628608326575991884069967852631109673883237554864705161301164531692809348673684861608625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanH0) - (((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) / (13 : Rat))) = N3.frac (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-22139266678967518592874939183974679261098708031628608326575991884069967852631109673883237554864705161301164531692809348673684861608625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (422777002528133103479810648788575972871496444976415123441704282475406037393219874181762729495642366768705318117543496555299498140811920166015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-347941504501956983228981881033449328348114570117314227273031204435113042280685780785560910087915401133116575742101786861248404755267975537563952968289287580875 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanH0) + (((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) / (13 : Rat))) = N3.frac (-347941504501956983228981881033449328348114570117314227273031204435113042280685780785560910087915401133116575742101786861248404755267975537563952968289287580875) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13966012453 : Int) * 1099511627776 - (-111728099625 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G014082P08AtanUp - q11EdgeS002G014082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-347941504501956983228981881033449328348114570117314227273031204435113042280685780785560910087915401133116575742101786861248404755267975537563952968289287580875 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanH0) + (((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P08AtanUp - q11EdgeS002G014082P08AtanDown)) = N3.frac (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G014082P08AtanSeries.lo = N3.frac (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76fce7e9f1c39eca
  have hBridge53 : q11EdgeS002G014082P08AtanSeries.hi = N3.frac (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35a848fed2cd7de4
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanH0) - (((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) / (13 : Rat))) = q11EdgeS002G014082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G014082P08AtanDown * q11EdgeS002G014082P08AtanH0) + (((-q11EdgeS002G014082P08AtanDown) * q11EdgeS002G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P08AtanUp - q11EdgeS002G014082P08AtanDown)) = q11EdgeS002G014082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_34997f85a518f21f : q11EdgeS002G014082P08AtanShifted.lo = N3.frac (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07de691a21b36bbb : q11EdgeS002G014082P08AtanShifted.hi = N3.frac (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanShifted_exact : atanS q11EdgeS002G014082P08AtanReduced = q11EdgeS002G014082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P08AtanReduced q11EdgeS002G014082P08AtanRatio q11EdgeS002G014082P08AtanIndex q11EdgeS002G014082P08AtanSeries q11EdgeS002G014082P08AtanShifted
    q11EdgeS002G014082P08AtanIndex_exact q11EdgeS002G014082P08AtanRatio_exact q11EdgeS002G014082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G014082P08AtanSeries.lo = N3.frac (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76fce7e9f1c39eca
  have hBridge9 : q11EdgeS002G014082P08AtanSeries.hi = N3.frac (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35a848fed2cd7de4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-347941504502022090887371213531385219188028010817136437725557572364123064740186993315319465948539392593458904666584167480238506453737491660277638003994853987125 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G014082P08AtanSeries.lo) = N3.frac (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-347941504498832112930115572809836349521091610645259880532223568313103026164100783675002324702174974723950020278970800103195876725749632113908985394697691114699 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G014082P08AtanSeries.hi) = N3.frac (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G014082P08AtanShifted.lo = N3.frac (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34997f85a518f21f
  have hBridge21 : q11EdgeS002G014082P08AtanShifted.hi = N3.frac (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07de691a21b36bbb
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G014082P08AtanSeries.lo) = q11EdgeS002G014082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G014082P08AtanSeries.hi) = q11EdgeS002G014082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G014082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f77644219291c582 : q11EdgeS002G014082P08AtanPositive.lo = N3.frac (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a71126451a1bd4e : q11EdgeS002G014082P08AtanPositive.hi = N3.frac (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P08AtanPositive_exact : atanP q11EdgeS002G014082P08AtanMagnitude = q11EdgeS002G014082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P08AtanMagnitude q11EdgeS002G014082P08AtanReduced q11EdgeS002G014082P08AtanShifted q11EdgeS002G014082P08AtanPositive
    q11EdgeS002G014082P08AtanReduced_exact q11EdgeS002G014082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P08AtanMagnitude = N3.frac (89767054625437000271) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (89767054625437000271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76777068269187000270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P08AtanShifted.lo = N3.frac (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34997f85a518f21f
  have hBridge24 : q11EdgeS002G014082P08AtanShifted.hi = N3.frac (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07de691a21b36bbb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (235444944708579282317411734210686773656636568649116259558626137857054663366248550941278137211038568835447501663930554206894782273720950682581892122518212249742742525826705337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P08AtanShifted.hi) = N3.frac (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (235444944707058182290266680738482751253094391986787047463451010452620703743441015978165368097047083441120544634628203501473857450107434883410534147853104888482144055940208711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P08AtanShifted.lo) = N3.frac (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P08AtanPositive.lo = N3.frac (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f77644219291c582
  have hBridge46 : q11EdgeS002G014082P08AtanPositive.hi = N3.frac (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a71126451a1bd4e
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P08AtanShifted.hi) = q11EdgeS002G014082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P08AtanShifted.lo) = q11EdgeS002G014082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P08AtanValue_exact : atanI q11EdgeS002G014082P08AtanArgument = q11EdgeS002G014082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P08AtanArgument q11EdgeS002G014082P08AtanMagnitude q11EdgeS002G014082P08AtanPositive q11EdgeS002G014082P08AtanValue
    q11EdgeS002G014082P08AtanMagnitude_exact q11EdgeS002G014082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P08AtanArgument = N3.frac (89767054625437000271) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (89767054625437000271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89767054625437000271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P08AtanPositive.lo = N3.frac (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f77644219291c582
  have hBridge10 : q11EdgeS002G014082P08AtanPositive.hi = N3.frac (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a71126451a1bd4e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1569097840294 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 296803703539572067381827637871546209738876366380438836506168592066235201438344600536853042979598080724289622232643824561084865196382415275529168483444100630328577462766665728 rfl
  have hInt13 : (2338040941787031487679584779996579721557744855121097802428905231773236131543162743793011412533393359107516590113608678505352908332915948807096304763994559321755581888856184903 : Int) * 1099511627776 < ((1569097840294 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1341528295712446938559773805390667165945552977664115090630218737665879763662195014182223638229516949929729163173199990979028371704833223947661759575038587369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P08AtanPositive.lo) = N3.frac (1569097840294) 1099511627776 := root129_rdn_cert (1569097840294 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1569097840296 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 330938880150754007405310796289461536709533394154570308447587186568004635156856706697730480669764262895293286621524592171902898993023043375868591651797166979257458715938258943 rfl
  have hInt17 : (2338040941788552587714921493465043838990995038999738081402502505897892860801652215404784756472887542575438930548956604364043927083558683683968228923165744879132134999035094969 : Int) * 1099511627776 ≤ (1569097840296 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1307393119101264998536290646972751838974895949889983618688800143164110329943682908021346200539350767758725498784319223368210337908192595847322336406685521020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G014082P08AtanPositive.hi) = N3.frac (1569097840296) 1099511627776 := root129_rup_cert (1569097840296 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P08AtanValue.lo = N3.frac (784548920147) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G014082P08AtanValue.hi = N3.frac (196137230037) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1569097840294 : Int) * 549755813888 = (784548920147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P08AtanPositive.lo) = q11EdgeS002G014082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1569097840296 : Int) * 137438953472 = (196137230037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P08AtanPositive.hi) = q11EdgeS002G014082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P08 : EV := ⟨⟨((-816220432505 : Rat) / 1099511627776), ((-204055107595 : Rat) / 274877906944)⟩, ⟨((316685576675 : Rat) / 2199023255552), ((158342790195 : Rat) / 1099511627776)⟩, ⟨((784548920147 : Rat) / 549755813888), ((196137230037 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G014082P08AtU_exact : edge q11EdgeS002G014082P08U q11EdgeS002G014082Y = q11EdgeS002G014082P08 := by
  refine q11Edge082_exact q11EdgeS002G014082P08U q11EdgeS002G014082Y q11EdgeS002G014082P08LogArgument q11EdgeS002G014082P08AtanArgument q11EdgeS002G014082P08LogValue q11EdgeS002G014082P08AtanValue q11EdgeS002G014082P08
    q11EdgeS002G014082P08LogArgument_exact q11EdgeS002G014082P08AtanArgument_exact q11EdgeS002G014082P08LogValue_exact q11EdgeS002G014082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P08U = N3.frac (89767054625437000271) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (89767054625437000271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89767054625437000271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P08LogValue.lo = N3.frac (316685576675) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P08LogValue.hi = N3.frac (158342790195) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316685576675 : Int) * (2199023255552 : Int) = (316685576675 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) = N3.frac (316685576675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158342790195 : Int) * (1099511627776 : Int) = (158342790195 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) = N3.frac (158342790195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P08AtanValue.lo = N3.frac (784548920147) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G014082P08AtanValue.hi = N3.frac (196137230037) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316685576675 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882337678877 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882337678877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89767054625437000271 : Int) * (-1882337678877 : Int) * (172704395696615703266239447040000 : Int) = (-168971909243269949731907759975667 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) - (1 : Rat))) = N3.frac (-168971909243269949731907759975667) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (784548920147 : Int) * (539701236551924072706998272 : Int) = (127390997106502509304609375 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.lo) = N3.frac (127390997106502509304609375) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-168971909243269949731907759975667 : Int) * 539701236551924072706998272 + (127390997106502509304609375 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (-128206790169189146754432759975667 : Int) * 172704395696615703266239447040000 * 539701236551924072706998272 := rfl
  have hBridge57 : ((q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.lo)) = N3.frac (-128206790169189146754432759975667) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158342790195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941168837581 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941168837581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89767054625437000271 : Int) * (-941168837581 : Int) * (86352197848307851633119723520000 : Int) = (-84485954454892670899204651984451 : Int) * 78536866429483645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) - (1 : Rat))) = N3.frac (-84485954454892670899204651984451) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134925309137981018176749568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (196137230037 : Int) * (134925309137981018176749568 : Int) = (31847749276666221033515625 : Int) * 15707373285896729 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.hi) = N3.frac (31847749276666221033515625) (134925309137981018176749568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134925309137981018176749568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-84485954454892670899204651984451 : Int) * 134925309137981018176749568 + (31847749276666221033515625 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-64103394917826289437754651984451 : Int) * 86352197848307851633119723520000 * 134925309137981018176749568 := rfl
  have hBridge77 : ((q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.hi)) = N3.frac (-64103394917826289437754651984451) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-816220432505 : Int) * 172704395696615703266239447040000 ≤ (-128206790169189146754432759975667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145096894745791363494916713873408 rfl
  have hInt80 : (-128206790169189146754432759975667 : Int) * 1099511627776 < ((-816220432505 : Int)+1) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27607500950824339771322733166591 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.lo))) = N3.frac (-816220432505) 1099511627776 := root129_rdn_cert (-816220432505 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-816220430380 : Int)-1) * 86352197848307851633119723520000 < (-64103394917826289437754651984451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24147553254741211254020609409023 rfl
  have hInt84 : (-64103394917826289437754651984451 : Int) * 1099511627776 ≤ (-816220430380 : Int) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62204644593566640379099114110976 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.hi))) = N3.frac (-816220430380) 1099511627776 := root129_rup_cert (-816220430380 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P08.g.lo = N3.frac (-816220432505) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-816220432505 : Int) * 1099511627776 = (-816220432505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.lo))) = q11EdgeS002G014082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P08.g.hi = N3.frac (-204055107595) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-816220430380 : Int) * 274877906944 = (-204055107595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P08AtanValue.hi))) = q11EdgeS002G014082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P08.l.lo = N3.frac (316685576675) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316685576675 : Int) * 2199023255552 = (316685576675 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.lo) = q11EdgeS002G014082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P08.l.hi = N3.frac (158342790195) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158342790195 : Int) * 1099511627776 = (158342790195 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P08LogValue.hi) = q11EdgeS002G014082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P08.a.lo = N3.frac (784548920147) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (784548920147 : Int) * 549755813888 = (784548920147 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G014082P08AtanValue.lo = q11EdgeS002G014082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P08.a.hi = N3.frac (196137230037) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (196137230037 : Int) * 137438953472 = (196137230037 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G014082P08AtanValue.hi = q11EdgeS002G014082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P08_exact : edge (q11EdgeS002G014082X - pinnedEdge 8) q11EdgeS002G014082Y = q11EdgeS002G014082P08 := by
  rw [q11EdgeS002G014082P08U_exact]
  exact q11EdgeS002G014082P08AtU_exact

end Li2Lean.P0.Q11Data
end
