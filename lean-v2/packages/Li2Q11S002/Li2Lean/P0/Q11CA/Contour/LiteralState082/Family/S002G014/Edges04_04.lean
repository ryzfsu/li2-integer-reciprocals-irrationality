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
def q11EdgeS002G014082P04U : Rat := ((129035487840178822771 : Rat) / 78536866429483645000)
def q11EdgeS002G014082P04LogArgument : Rat := ((16818896867688497984499865686863428118441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082P04AtanArgument : Rat := ((129035487840178822771 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082P04U_exact : q11EdgeS002G014082X - pinnedEdge 4 = q11EdgeS002G014082P04U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (24 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (129035487840178822771 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 4) = N3.frac (129035487840178822771) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P04U = N3.frac (129035487840178822771) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129035487840178822771 : Int) * 78536866429483645000 = (129035487840178822771 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 4) = q11EdgeS002G014082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P04LogArgument_exact : q11EdgeS002G014082P04U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P04LogArgument := by
  have hBridge1 : q11EdgeS002G014082P04U = N3.frac (129035487840178822771) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129035487840178822771 : Int) * (129035487840178822771 : Int) * (6168039388562555137569341322486025000000 : Int) = (16650157122152936832585803186863428118441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082P04U * q11EdgeS002G014082P04U) = N3.frac (16650157122152936832585803186863428118441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04U ^ 2) = (q11EdgeS002G014082P04U * q11EdgeS002G014082P04U) := pow_two q11EdgeS002G014082P04U
  have hBridge8 : (q11EdgeS002G014082P04U ^ 2) = N3.frac (16650157122152936832585803186863428118441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16650157122152936832585803186863428118441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (16818896867688497984499865686863428118441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P04U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (16818896867688497984499865686863428118441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P04LogArgument = N3.frac (16818896867688497984499865686863428118441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16818896867688497984499865686863428118441 : Int) * 6168039388562555137569341322486025000000 = (16818896867688497984499865686863428118441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P04U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P04AtanArgument_exact : q11EdgeS002G014082P04U / q11EdgeS002G014082Y = q11EdgeS002G014082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P04U = N3.frac (129035487840178822771) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129035487840178822771 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (129035487840178822771 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P04U / q11EdgeS002G014082Y) = N3.frac (129035487840178822771) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P04AtanArgument = N3.frac (129035487840178822771) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129035487840178822771 : Int) * 12989986356250000000 = (129035487840178822771 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P04U / q11EdgeS002G014082Y) = q11EdgeS002G014082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P04LogK : Int := 2
def q11EdgeS002G014082P04LogDown : Rat := ((749532043629 : Rat) / 1099511627776)
def q11EdgeS002G014082P04LogUp : Rat := ((374766021815 : Rat) / 549755813888)
def q11EdgeS002G014082P04LogY : Rat := ((-349979584147 : Rat) / 1849043671405)
theorem q11EdgeS002G014082P04LogK_exact : logRed q11EdgeS002G014082P04LogArgument = q11EdgeS002G014082P04LogK := by
  have hBridge1 : q11EdgeS002G014082P04LogArgument = N3.frac (16818896867688497984499865686863428118441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1119564305166346773372779416571562891161 : Int) * 16818896867688497984499865686863428118441 + (-3052807448061119112007734214351652771532 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P04LogArgument.num = (16818896867688497984499865686863428118441 : Int) ∧ q11EdgeS002G014082P04LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (1119564305166346773372779416571562891161) (-3052807448061119112007734214351652771532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16818896867688497984499865686863428118441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16818896867688497984499865686863428118441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16818896867688497984499865686863428118441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12336078777125110275138682644972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16818896867688497984499865686863428118441 : Int) * 1 * (12336078777125110275138682644972050000000 : Int) = (16818896867688497984499865686863428118441 : Int) * 6168039388562555137569341322486025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P04LogArgument / pow2z (1 : Int)) = N3.frac (16818896867688497984499865686863428118441) (12336078777125110275138682644972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12336078777125110275138682644972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12336078777125110275138682644972049999999 rfl
  have hInt41 : (4 : Int) * 12336078777125110275138682644972050000000 < (16818896867688497984499865686863428118441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1112375494565052852944866480702084355322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16818896867688497984499865686863428118441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G014082P04LogDown_exact : rdn (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK) = q11EdgeS002G014082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogArgument = N3.frac (16818896867688497984499865686863428118441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16818896867688497984499865686863428118441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (16818896867688497984499865686863428118441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK) = N3.frac (16818896867688497984499865686863428118441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24672157554250220550277365289944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749532043629 : Int) * 24672157554250220550277365289944100000000 ≤ (16818896867688497984499865686863428118441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15009873576575990063024754139493933417216 rfl
  have hInt18 : (16818896867688497984499865686863428118441 : Int) * 1099511627776 < ((749532043629 : Int)+1) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9662283977674230487252611150450166582783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK)) = N3.frac (749532043629) 1099511627776 := root129_rdn_cert (749532043629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P04LogDown = N3.frac (749532043629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749532043629 : Int) * 1099511627776 = (749532043629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK)) = q11EdgeS002G014082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P04LogUp_exact : rup (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK) = q11EdgeS002G014082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogArgument = N3.frac (16818896867688497984499865686863428118441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16818896867688497984499865686863428118441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (16818896867688497984499865686863428118441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK) = N3.frac (16818896867688497984499865686863428118441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24672157554250220550277365289944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749532043630 : Int)-1) * 24672157554250220550277365289944100000000 < (16818896867688497984499865686863428118441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15009873576575990063024754139493933417215 rfl
  have hInt18 : (16818896867688497984499865686863428118441 : Int) * 1099511627776 ≤ (749532043630 : Int) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9662283977674230487252611150450166582784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK)) = N3.frac (749532043630) 1099511627776 := root129_rup_cert (749532043630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P04LogUp = N3.frac (374766021815) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749532043630 : Int) * 549755813888 = (374766021815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P04LogArgument / pow2z q11EdgeS002G014082P04LogK)) = q11EdgeS002G014082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P04LogY_exact : logCoordinate q11EdgeS002G014082P04LogDown = q11EdgeS002G014082P04LogY := by
  have hBridge1 : q11EdgeS002G014082P04LogDown = N3.frac (749532043629) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749532043629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349979584147 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P04LogDown - (1 : Rat)) = N3.frac (-349979584147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749532043629 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849043671405 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P04LogDown + (1 : Rat)) = N3.frac (1849043671405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349979584147 : Int) * 1099511627776 * (1849043671405 : Int) = (-349979584147 : Int) * 1099511627776 * (1849043671405 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P04LogDown - (1 : Rat)) / (q11EdgeS002G014082P04LogDown + (1 : Rat))) = N3.frac (-349979584147) (1849043671405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P04LogDown = ((q11EdgeS002G014082P04LogDown - (1 : Rat)) / (q11EdgeS002G014082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P04LogDown = N3.frac (-349979584147) (1849043671405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt23 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349979584147 : Int) * 1849043671405 = (-349979584147 : Int) * 1849043671405 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P04LogDown = q11EdgeS002G014082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P04LogH0 : Rat := ((46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716 : Rat) / 46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875)
def q11EdgeS002G014082P04LogH1 : Rat := ((4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049 : Rat) / 13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875)
def q11EdgeS002G014082P04LogH2 : Rat := ((812142948723026024347507775017781039516743217772385305353262805922601621536 : Rat) / 3956564101488391079466227418245286938848613858282065330228539765699162796875)
def q11EdgeS002G014082P04LogH3 : Rat := ((170061703859491740078409080568799153246547670183529 : Rat) / 1157241152226745799388484085446218208064493960361875)
def q11EdgeS002G014082P04LogH4 : Rat := ((38710958870269061244872756 : Rat) / 338477287377525279852728475)
def q11EdgeS002G014082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P04LogP1 : Rat := ((122485709319707053717609 : Rat) / 3418962498762881614674025)
def q11EdgeS002G014082P04LogP2 : Rat := ((15002748987551771396017448496356126707516676881 : Rat) / 11689304567946927266550344297436547556207009700625)
def q11EdgeS002G014082P04LogP3 : Rat := ((1837622351485795570122135171605637611337999503269567073432076672897529 : Rat) / 39965293954428192721881085032780676149985998568505710406348886522213765625)
def q11EdgeS002G014082P04LogP4 : Rat := ((225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161 : Rat) / 136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625)
def q11EdgeS002G014082P04LogP5 : Rat := ((27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049 : Rat) / 467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625)
def q11EdgeS002G014082P04LogP6 : Rat := ((3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841 : Rat) / 1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625)
theorem q11EdgeS002G014082P04LogH6_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 6 0 = q11EdgeS002G014082P04LogH6 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P04LogH5_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 5 1 = q11EdgeS002G014082P04LogH5 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122485709319707053717609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3418962498762881614674025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH6)) = q11EdgeS002G014082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 5 0 q11EdgeS002G014082P04LogH6 q11EdgeS002G014082P04LogH5 q11EdgeS002G014082P04LogH6_exact hBridge32
theorem q11EdgeS002G014082P04LogH4_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 4 2 = q11EdgeS002G014082P04LogH4 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH4 = N3.frac (38710958870269061244872756) (338477287377525279852728475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37608587486391697761414275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122485709319707053717609 : Int) * (1 : Int) * (37608587486391697761414275 : Int) = (122485709319707053717609 : Int) * 3418962498762881614674025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH5) = N3.frac (122485709319707053717609) (37608587486391697761414275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37608587486391697761414275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338477287377525279852728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37608587486391697761414275 + (122485709319707053717609 : Int) * 9) * (338477287377525279852728475 : Int) = (38710958870269061244872756 : Int) * 9 * 37608587486391697761414275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH5)) = N3.frac (38710958870269061244872756) (338477287377525279852728475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338477287377525279852728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338477287377525279852728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38710958870269061244872756 : Int) * 338477287377525279852728475 = (38710958870269061244872756 : Int) * 338477287377525279852728475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH5)) = q11EdgeS002G014082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 4 1 q11EdgeS002G014082P04LogH5 q11EdgeS002G014082P04LogH4 q11EdgeS002G014082P04LogH5_exact hBridge32
theorem q11EdgeS002G014082P04LogH3_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 3 3 = q11EdgeS002G014082P04LogH3 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH3 = N3.frac (170061703859491740078409080568799153246547670183529) (1157241152226745799388484085446218208064493960361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P04LogH4 = N3.frac (38710958870269061244872756) (338477287377525279852728475) := rfl
  have hInt19 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338477287377525279852728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1157241152226745799388484085446218208064493960361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122485709319707053717609 : Int) * (38710958870269061244872756 : Int) * (1157241152226745799388484085446218208064493960361875 : Int) = (4741539255670911594339925505053694951619961560404 : Int) * 3418962498762881614674025 * 338477287377525279852728475 := rfl
  have hBridge23 : ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH4) = N3.frac (4741539255670911594339925505053694951619961560404) (1157241152226745799388484085446218208064493960361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1157241152226745799388484085446218208064493960361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1157241152226745799388484085446218208064493960361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1157241152226745799388484085446218208064493960361875 + (4741539255670911594339925505053694951619961560404 : Int) * 7) * (1157241152226745799388484085446218208064493960361875 : Int) = (170061703859491740078409080568799153246547670183529 : Int) * 7 * 1157241152226745799388484085446218208064493960361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH4)) = N3.frac (170061703859491740078409080568799153246547670183529) (1157241152226745799388484085446218208064493960361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1157241152226745799388484085446218208064493960361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1157241152226745799388484085446218208064493960361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170061703859491740078409080568799153246547670183529 : Int) * 1157241152226745799388484085446218208064493960361875 = (170061703859491740078409080568799153246547670183529 : Int) * 1157241152226745799388484085446218208064493960361875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH4)) = q11EdgeS002G014082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 3 2 q11EdgeS002G014082P04LogH4 q11EdgeS002G014082P04LogH3 q11EdgeS002G014082P04LogH4_exact hBridge32
theorem q11EdgeS002G014082P04LogH2_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 2 4 = q11EdgeS002G014082P04LogH2 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH2 = N3.frac (812142948723026024347507775017781039516743217772385305353262805922601621536) (3956564101488391079466227418245286938848613858282065330228539765699162796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P04LogH3 = N3.frac (170061703859491740078409080568799153246547670183529) (1157241152226745799388484085446218208064493960361875) := rfl
  have hInt19 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1157241152226745799388484085446218208064493960361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122485709319707053717609 : Int) * (170061703859491740078409080568799153246547670183529 : Int) * (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) = (20830128425347808454262291368723651747020446115972239307554852782769062161 : Int) * 3418962498762881614674025 * 1157241152226745799388484085446218208064493960361875 := rfl
  have hBridge23 : ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH3) = N3.frac (20830128425347808454262291368723651747020446115972239307554852782769062161) (3956564101488391079466227418245286938848613858282065330228539765699162796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3956564101488391079466227418245286938848613858282065330228539765699162796875 + (20830128425347808454262291368723651747020446115972239307554852782769062161 : Int) * 5) * (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) = (812142948723026024347507775017781039516743217772385305353262805922601621536 : Int) * 5 * 3956564101488391079466227418245286938848613858282065330228539765699162796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH3)) = N3.frac (812142948723026024347507775017781039516743217772385305353262805922601621536) (3956564101488391079466227418245286938848613858282065330228539765699162796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (812142948723026024347507775017781039516743217772385305353262805922601621536 : Int) * 3956564101488391079466227418245286938848613858282065330228539765699162796875 = (812142948723026024347507775017781039516743217772385305353262805922601621536 : Int) * 3956564101488391079466227418245286938848613858282065330228539765699162796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH3)) = q11EdgeS002G014082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 2 3 q11EdgeS002G014082P04LogH3 q11EdgeS002G014082P04LogH2 q11EdgeS002G014082P04LogH3_exact hBridge32
theorem q11EdgeS002G014082P04LogH1_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 1 5 = q11EdgeS002G014082P04LogH1 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH1 = N3.frac (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049) (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P04LogH2 = N3.frac (812142948723026024347507775017781039516743217772385305353262805922601621536) (3956564101488391079466227418245286938848613858282065330228539765699162796875) := rfl
  have hInt19 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3956564101488391079466227418245286938848613858282065330228539765699162796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122485709319707053717609 : Int) * (812142948723026024347507775017781039516743217772385305353262805922601621536 : Int) * (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) = (99475905143338316551425604982695339183477816065701367045693004764179680943662108433608120436827424 : Int) * 3418962498762881614674025 * 3956564101488391079466227418245286938848613858282065330228539765699162796875 := rfl
  have hBridge23 : ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH2) = N3.frac (99475905143338316551425604982695339183477816065701367045693004764179680943662108433608120436827424) (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 + (99475905143338316551425604982695339183477816065701367045693004764179680943662108433608120436827424 : Int) * 3) * (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) = (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049 : Int) * 3 * 13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH2)) = N3.frac (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049) (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049 : Int) * 13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 = (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049 : Int) * 13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH2)) = q11EdgeS002G014082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 1 4 q11EdgeS002G014082P04LogH2 q11EdgeS002G014082P04LogH1 q11EdgeS002G014082P04LogH2_exact hBridge32
theorem q11EdgeS002G014082P04LogH0_exact : hsum (q11EdgeS002G014082P04LogY ^ 2) 0 6 = q11EdgeS002G014082P04LogH0 := by
  have hBridge1 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt2 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge6 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge8 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P04LogH0 = N3.frac (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716) (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P04LogH1 = N3.frac (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049) (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875) := rfl
  have hInt19 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122485709319707053717609 : Int) * (4608590667456760014337264307646731218460768337443767180666956154908814628290151195851652240574718049 : Int) * (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) = (564486496867623421282019873237486611833972803979805654983193081919755439613032974842981707851057580225760187458282441424841 : Int) * 3418962498762881614674025 * 13527344286940265093357516107992107637831871564134197440863789450433904842039467262254132360413671875 := rfl
  have hBridge23 : ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH1) = N3.frac (564486496867623421282019873237486611833972803979805654983193081919755439613032974842981707851057580225760187458282441424841) (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 + (564486496867623421282019873237486611833972803979805654983193081919755439613032974842981707851057580225760187458282441424841 : Int) * 1) * (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) = (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716 : Int) * 1 * 46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH1)) = N3.frac (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716) (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716 : Int) * 46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 = (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716 : Int) * 46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P04LogY ^ 2) * q11EdgeS002G014082P04LogH1)) = q11EdgeS002G014082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 0 5 q11EdgeS002G014082P04LogH1 q11EdgeS002G014082P04LogH0 q11EdgeS002G014082P04LogH1_exact hBridge32
theorem q11EdgeS002G014082P04LogP0_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P04LogP0 := by
  have hBridge1 : q11EdgeS002G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P04LogP1_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P04LogP1 := by
  have hBridge1 : q11EdgeS002G014082P04LogP1 = N3.frac (122485709319707053717609) (3418962498762881614674025) := rfl
  have hBridge2 : q11EdgeS002G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt4 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge8 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge10 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122485709319707053717609 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1 * 3418962498762881614674025 := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogP0 * (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122485709319707053717609 : Int) * 3418962498762881614674025 = (122485709319707053717609 : Int) * 3418962498762881614674025 := rfl
  have hBridge19 : (q11EdgeS002G014082P04LogP0 * (q11EdgeS002G014082P04LogY ^ 2)) = q11EdgeS002G014082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 0 q11EdgeS002G014082P04LogP0 q11EdgeS002G014082P04LogP1 q11EdgeS002G014082P04LogP0_exact hBridge19
theorem q11EdgeS002G014082P04LogP2_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P04LogP2 := by
  have hBridge1 : q11EdgeS002G014082P04LogP2 = N3.frac (15002748987551771396017448496356126707516676881) (11689304567946927266550344297436547556207009700625) := rfl
  have hBridge2 : q11EdgeS002G014082P04LogP1 = N3.frac (122485709319707053717609) (3418962498762881614674025) := rfl
  have hBridge3 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt4 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge8 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge10 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge9.trans hBridge8
  have hInt11 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11689304567946927266550344297436547556207009700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122485709319707053717609 : Int) * (122485709319707053717609 : Int) * (11689304567946927266550344297436547556207009700625 : Int) = (15002748987551771396017448496356126707516676881 : Int) * 3418962498762881614674025 * 3418962498762881614674025 := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogP1 * (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (15002748987551771396017448496356126707516676881) (11689304567946927266550344297436547556207009700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11689304567946927266550344297436547556207009700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11689304567946927266550344297436547556207009700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15002748987551771396017448496356126707516676881 : Int) * 11689304567946927266550344297436547556207009700625 = (15002748987551771396017448496356126707516676881 : Int) * 11689304567946927266550344297436547556207009700625 := rfl
  have hBridge19 : (q11EdgeS002G014082P04LogP1 * (q11EdgeS002G014082P04LogY ^ 2)) = q11EdgeS002G014082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 1 q11EdgeS002G014082P04LogP1 q11EdgeS002G014082P04LogP2 q11EdgeS002G014082P04LogP1_exact hBridge19
theorem q11EdgeS002G014082P04LogP3_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P04LogP3 := by
  have hBridge1 : q11EdgeS002G014082P04LogP3 = N3.frac (1837622351485795570122135171605637611337999503269567073432076672897529) (39965293954428192721881085032780676149985998568505710406348886522213765625) := rfl
  have hBridge2 : q11EdgeS002G014082P04LogP2 = N3.frac (15002748987551771396017448496356126707516676881) (11689304567946927266550344297436547556207009700625) := rfl
  have hBridge3 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt4 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge8 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge10 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge9.trans hBridge8
  have hInt11 : (11689304567946927266550344297436547556207009700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39965293954428192721881085032780676149985998568505710406348886522213765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15002748987551771396017448496356126707516676881 : Int) * (122485709319707053717609 : Int) * (39965293954428192721881085032780676149985998568505710406348886522213765625 : Int) = (1837622351485795570122135171605637611337999503269567073432076672897529 : Int) * 11689304567946927266550344297436547556207009700625 * 3418962498762881614674025 := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogP2 * (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (1837622351485795570122135171605637611337999503269567073432076672897529) (39965293954428192721881085032780676149985998568505710406348886522213765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39965293954428192721881085032780676149985998568505710406348886522213765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39965293954428192721881085032780676149985998568505710406348886522213765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1837622351485795570122135171605637611337999503269567073432076672897529 : Int) * 39965293954428192721881085032780676149985998568505710406348886522213765625 = (1837622351485795570122135171605637611337999503269567073432076672897529 : Int) * 39965293954428192721881085032780676149985998568505710406348886522213765625 := rfl
  have hBridge19 : (q11EdgeS002G014082P04LogP2 * (q11EdgeS002G014082P04LogY ^ 2)) = q11EdgeS002G014082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 2 q11EdgeS002G014082P04LogP2 q11EdgeS002G014082P04LogP3 q11EdgeS002G014082P04LogP2_exact hBridge19
theorem q11EdgeS002G014082P04LogP4_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P04LogP4 := by
  have hBridge1 : q11EdgeS002G014082P04LogP4 = N3.frac (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161) (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625) := rfl
  have hBridge2 : q11EdgeS002G014082P04LogP3 = N3.frac (1837622351485795570122135171605637611337999503269567073432076672897529) (39965293954428192721881085032780676149985998568505710406348886522213765625) := rfl
  have hBridge3 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt4 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge8 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge10 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge9.trans hBridge8
  have hInt11 : (39965293954428192721881085032780676149985998568505710406348886522213765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1837622351485795570122135171605637611337999503269567073432076672897529 : Int) * (122485709319707053717609 : Int) * (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 : Int) = (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161 : Int) * 39965293954428192721881085032780676149985998568505710406348886522213765625 * 3418962498762881614674025 := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogP3 * (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161) (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161 : Int) * 136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 = (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161 : Int) * 136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 := rfl
  have hBridge19 : (q11EdgeS002G014082P04LogP3 * (q11EdgeS002G014082P04LogY ^ 2)) = q11EdgeS002G014082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 3 q11EdgeS002G014082P04LogP3 q11EdgeS002G014082P04LogP4 q11EdgeS002G014082P04LogP3_exact hBridge19
theorem q11EdgeS002G014082P04LogP5_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P04LogP5 := by
  have hBridge1 : q11EdgeS002G014082P04LogP5 = N3.frac (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049) (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625) := rfl
  have hBridge2 : q11EdgeS002G014082P04LogP4 = N3.frac (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161) (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625) := rfl
  have hBridge3 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt4 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge8 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge10 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge9.trans hBridge8
  have hInt11 : (136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225082477183485701674617154199526150283264285067201949852810613796789510673694076733359888161 : Int) * (122485709319707053717609 : Int) * (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 : Int) = (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049 : Int) * 136639841282224899932904203111031390281130015799335327685492822731655604465045123861152852125390625 * 3418962498762881614674025 := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogP4 * (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049) (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049 : Int) * 467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 = (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049 : Int) * 467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 := rfl
  have hBridge19 : (q11EdgeS002G014082P04LogP4 * (q11EdgeS002G014082P04LogY ^ 2)) = q11EdgeS002G014082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 4 q11EdgeS002G014082P04LogP4 q11EdgeS002G014082P04LogP5 q11EdgeS002G014082P04LogP4_exact hBridge19
theorem q11EdgeS002G014082P04LogP6_exact : (q11EdgeS002G014082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P04LogP6 := by
  have hBridge1 : q11EdgeS002G014082P04LogP6 = N3.frac (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841) (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625) := rfl
  have hBridge2 : q11EdgeS002G014082P04LogP5 = N3.frac (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049) (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625) := rfl
  have hBridge3 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hInt4 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge8 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge10 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge9.trans hBridge8
  have hInt11 : (467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27569386873256024884771134754884294146883597702299644451513996359710534274648773712685091714578080491912555516327049 : Int) * (122485709319707053717609 : Int) * (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 : Int) = (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841 : Int) * 467166493180839189618588416855245341825988404804320291714322193378767072351666246627189959936028379816416131534285166015625 * 3418962498762881614674025 := rfl
  have hBridge15 : (q11EdgeS002G014082P04LogP5 * (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841) (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841 : Int) * 1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 = (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841 : Int) * 1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 := rfl
  have hBridge19 : (q11EdgeS002G014082P04LogP5 * (q11EdgeS002G014082P04LogY ^ 2)) = q11EdgeS002G014082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04LogY ^ 2) 5 q11EdgeS002G014082P04LogP5 q11EdgeS002G014082P04LogP6 q11EdgeS002G014082P04LogP5_exact hBridge19
def q11EdgeS002G014082P04LogPositive : QI := ⟨((551472176207 : Rat) / 549755813888), ((551472177121 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082P04LogPositive_exact : logPos q11EdgeS002G014082P04LogArgument q11EdgeS002G014082P04LogK = q11EdgeS002G014082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P04LogArgument q11EdgeS002G014082P04LogK q11EdgeS002G014082P04LogDown q11EdgeS002G014082P04LogUp q11EdgeS002G014082P04LogY q11EdgeS002G014082P04LogH0 q11EdgeS002G014082P04LogP6 q11EdgeS002G014082P04LogPositive
    q11EdgeS002G014082P04LogDown_exact q11EdgeS002G014082P04LogUp_exact q11EdgeS002G014082P04LogY_exact q11EdgeS002G014082P04LogH0_exact q11EdgeS002G014082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04LogDown = N3.frac (749532043629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P04LogUp = N3.frac (374766021815) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082P04LogY = N3.frac (-349979584147) (1849043671405) := rfl
  have hBridge7 : q11EdgeS002G014082P04LogH0 = N3.frac (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716) (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875) := rfl
  have hBridge8 : q11EdgeS002G014082P04LogP6 = N3.frac (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841) (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (749532043629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749532043628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849043671405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849043671404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349979584147 : Int) * 1 < (0 : Int) * 1849043671405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349979584146 rfl
  have hBridge16 : q11EdgeS002G014082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082P04LogY) = N3.frac (349979584147) (1849043671405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349979584147) (1849043671405))
  have hInt18 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349979584147 : Int) * (46813969321770703193522273141906775452606824879607514534701090226417695602427991390934787741517867182050957209352513876971716 : Int) * (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) = (-16383933515503726337356690018386680391545044278459091277430945758389191180459779070511853119372136482944572746692484425791607885360986252 : Int) * 1849043671405 * 46249482824903079772240253268669288840772852075627708879717897144497940162814958416091806033666809601825197021894231435546875 := rfl
  have hBridge22 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0) = N3.frac (-16383933515503726337356690018386680391545044278459091277430945758389191180459779070511853119372136482944572746692484425791607885360986252) (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16383933515503726337356690018386680391545044278459091277430945758389191180459779070511853119372136482944572746692484425791607885360986252 : Int) * (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) = (-32767867031007452674713380036773360783090088556918182554861891516778382360919558141023706238744272965889145493384968851583215770721972504 : Int) * 1 * 85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) = N3.frac (-32767867031007452674713380036773360783090088556918182554861891516778382360919558141023706238744272965889145493384968851583215770721972504) (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2953338261924928105407192840409714797222147073099978680361622474887338394313024718059169150838594402375303522244680266009735405411373286264371884585987548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349979584147 : Int) * (3376855906680184796582444118321770815031251883040010474982390281633450545021446033877764596432973069199689361091994894187432271492534305841 : Int) * (2953338261924928105407192840409714797222147073099978680361622474887338394313024718059169150838594402375303522244680266009735405411373286264371884585987548828125 : Int) = (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * 1849043671405 * 1597224720863854650114065211342170828927148626217862588678354761515313456271159518908598857901508084459511258367990274671397603874904508242431640625 := rfl
  have hBridge32 : ((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) = N3.frac (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627) (2953338261924928105407192840409714797222147073099978680361622474887338394313024718059169150838594402375303522244680266009735405411373286264371884585987548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849043671405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349979584147 : Int) * (-349979584147 : Int) * (3418962498762881614674025 : Int) = (122485709319707053717609 : Int) * 1849043671405 * 1849043671405 := rfl
  have hBridge37 : (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) = N3.frac (122485709319707053717609) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082P04LogY ^ 2) = (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogY) := pow_two q11EdgeS002G014082P04LogY
  have hBridge39 : (q11EdgeS002G014082P04LogY ^ 2) = N3.frac (122485709319707053717609) (3418962498762881614674025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3418962498762881614674025 - (122485709319707053717609 : Int) * 1) * (3418962498762881614674025 : Int) = (3296476789443174560956416 : Int) * 1 * 3418962498762881614674025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2)) = N3.frac (3296476789443174560956416) (3418962498762881614674025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2953338261924928105407192840409714797222147073099978680361622474887338394313024718059169150838594402375303522244680266009735405411373286264371884585987548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3418962498762881614674025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2847533728531011579084140173988756003187529039553511789256367369359339815527030102657124289782803400676459712543918208679462961474700743202628121395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3296476789443174560956416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * 3418962498762881614674025 * (2847533728531011579084140173988756003187529039553511789256367369359339815527030102657124289782803400676459712543918208679462961474700743202628121395200000000000 : Int) = (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * 2953338261924928105407192840409714797222147073099978680361622474887338394313024718059169150838594402375303522244680266009735405411373286264371884585987548828125 * (3296476789443174560956416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))) = N3.frac (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627) (2847533728531011579084140173988756003187529039553511789256367369359339815527030102657124289782803400676459712543918208679462961474700743202628121395200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2847533728531011579084140173988756003187529039553511789256367369359339815527030102657124289782803400676459712543918208679462961474700743202628121395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * (1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 : Int) = (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * 1 * 2847533728531011579084140173988756003187529039553511789256367369359339815527030102657124289782803400676459712543918208679462961474700743202628121395200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2)))) = N3.frac (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627) (1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G014082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G014082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((374766021815 : Int) * 1099511627776 - (749532043629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G014082P04LogUp - q11EdgeS002G014082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749532043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749532043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (749532043629 : Int) = (1 : Int) * 1099511627776 * (749532043629 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082P04LogUp - q11EdgeS002G014082P04LogDown) / q11EdgeS002G014082P04LogDown) = N3.frac (1) (749532043629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3132287101384112736992554191387631603506281943508862968182004106295273797079733112922836718761083740744105683798310029547409257622170817522890933534720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32767867031007452674713380036773360783090088556918182554861891516778382360919558141023706238744272965889145493384968851583215770721972504 : Int) * 1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 - (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * 85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375) * (3132287101384112736992554191387631603506281943508862968182004106295273797079733112922836718761083740744105683798310029547409257622170817522890933534720000000000 : Int) = (-1200205703791986222779104116520726046264327494881625897920227640840871715742696838047118672130900531366654783233743941804454912596614851065537510592103265874509 : Int) * 85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 * 1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) = N3.frac (-1200205703791986222779104116520726046264327494881625897920227640840871715742696838047118672130900531366654783233743941804454912596614851065537510592103265874509) (3132287101384112736992554191387631603506281943508862968182004106295273797079733112922836718761083740744105683798310029547409257622170817522890933534720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3132287101384112736992554191387631603506281943508862968182004106295273797079733112922836718761083740744105683798310029547409257622170817522890933534720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1200205703791986222779104116520726046264327494881625897920227640840871715742696838047118672130900531366654783233743941804454912596614851065537510592103265874509 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3132287101384112736992554191387631603506281943508862968182004106295273797079733112922836718761083740744105683798310029547409257622170817522890933534720000000000) * (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 : Int) = (153421203235614081955695665623091856292849737187442151113572504102253782927053951877155285359336565497006309456943787282975490258301979623192811018377927383866042178951 : Int) * 3132287101384112736992554191387631603506281943508862968182004106295273797079733112922836718761083740744105683798310029547409257622170817522890933534720000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogK : Rat) * L2.lo)) = N3.frac (153421203235614081955695665623091856292849737187442151113572504102253782927053951877155285359336565497006309456943787282975490258301979623192811018377927383866042178951) (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1740159500768951520551418995215350890836823301949368315656668947941818776155407284957131510422824300413392046554616683081894032012317120846050518630400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32767867031007452674713380036773360783090088556918182554861891516778382360919558141023706238744272965889145493384968851583215770721972504 : Int) * 1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 + (1181830625944271714433035579331119413381278790835153548196860897914129233631296184133142527289571194317357536696556494878364813850684759373364493102627 : Int) * 85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375) * (1740159500768951520551418995215350890836823301949368315656668947941818776155407284957131510422824300413392046554616683081894032012317120846050518630400000000000 : Int) = (-666780943662184149235726985008538609559667820002221787914195571541490980511404561149675256636151895162523071242983766855336852851005372290291427416277497901639 : Int) * 85517313523141281385354709105627313696913030859571633546902100076748637074111374169342796660028408660651968490400781861174357373974609375 * 1423766864265505789542070086994378001593764519776755894628183684679669907763515051328562144891401700338229856271959104339731480737350371601314060697600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) = N3.frac (-666780943662184149235726985008538609559667820002221787914195571541490980511404561149675256636151895162523071242983766855336852851005372290291427416277497901639) (1740159500768951520551418995215350890836823301949368315656668947941818776155407284957131510422824300413392046554616683081894032012317120846050518630400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1740159500768951520551418995215350890836823301949368315656668947941818776155407284957131510422824300413392046554616683081894032012317120846050518630400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749532043629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15661435506920563684962770956938158017531409717544314840910020531476368985398665564614183593805418703720528418991550147737046288110854087614454667673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-666780943662184149235726985008538609559667820002221787914195571541490980511404561149675256636151895162523071242983766855336852851005372290291427416277497901639 : Int) * 749532043629 + (1 : Int) * 1740159500768951520551418995215350890836823301949368315656668947941818776155407284957131510422824300413392046554616683081894032012317120846050518630400000000000) * (15661435506920563684962770956938158017531409717544314840910020531476368985398665564614183593805418703720528418991550147737046288110854087614454667673600000000000 : Int) = (-6001028492938762391878240730023328862806815878507885196368490515590923336492085772907311607733889212411194749702214705725520736749092147827909608628097481114751 : Int) * 1740159500768951520551418995215350890836823301949368315656668947941818776155407284957131510422824300413392046554616683081894032012317120846050518630400000000000 * 749532043629 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogUp - q11EdgeS002G014082P04LogDown) / q11EdgeS002G014082P04LogDown)) = N3.frac (-6001028492938762391878240730023328862806815878507885196368490515590923336492085772907311607733889212411194749702214705725520736749092147827909608628097481114751) (15661435506920563684962770956938158017531409717544314840910020531476368985398665564614183593805418703720528418991550147737046288110854087614454667673600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15661435506920563684962770956938158017531409717544314840910020531476368985398665564614183593805418703720528418991550147737046288110854087614454667673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6001028492938762391878240730023328862806815878507885196368490515590923336492085772907311607733889212411194749702214705725520736749092147827909608628097481114751 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15661435506920563684962770956938158017531409717544314840910020531476368985398665564614183593805418703720528418991550147737046288110854087614454667673600000000000) * (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 : Int) = (153421203489727057756951551595690904104224220955158172688452489532415148863608819634882184684447998851999547090284762289852393413301639855568319191313870317782281527929 : Int) * 15661435506920563684962770956938158017531409717544314840910020531476368985398665564614183593805418703720528418991550147737046288110854087614454667673600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogUp - q11EdgeS002G014082P04LogDown) / q11EdgeS002G014082P04LogDown)) + ((q11EdgeS002G014082P04LogK : Rat) * L2.hi)) = N3.frac (153421203489727057756951551595690904104224220955158172688452489532415148863608819634882184684447998851999547090284762289852393413301639855568319191313870317782281527929) (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102944352414 : Int) * 152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 ≤ (153421203235614081955695665623091856292849737187442151113572504102253782927053951877155285359336565497006309456943787282975490258301979623192811018377927383866042178951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117099016493200249502948467339211318513505274894543493660729827075670637414105960670022407301021258890801057319801015312861122748489656299324791287677236109087894142976 rfl
  have hInt115 : (153421203235614081955695665623091856292849737187442151113572504102253782927053951877155285359336565497006309456943787282975490258301979623192811018377927383866042178951 : Int) * 1099511627776 < ((1102944352414 : Int)+1) * 152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35844689629070880233016092787137880876449898128350205957532092177028278458927882734412979357234783137719728021913341598633469908842903150035117576322763890912105857023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogK : Rat) * L2.lo))) = N3.frac (1102944352414) 1099511627776 := root129_rdn_cert (1102944352414 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102944354242 : Int)-1) * 152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 < (153421203489727057756951551595690904104224220955158172688452489532415148863608819634882184684447998851999547090284762289852393413301639855568319191313870317782281527929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89119593346003272729121108971232888418536521578782143256090379643792727215996339381118903404388040490443517057827520023826792628032948818761621007366761144311196155903 rfl
  have hInt119 : (153421203489727057756951551595690904104224220955158172688452489532415148863608819634882184684447998851999547090284762289852393413301639855568319191313870317782281527929 : Int) * 1099511627776 ≤ (1102944354242 : Int) * 152943706122271129735964560126349199389955173022893699618261919252698915873033843404435386658256042028520785341714356911494592657332559449359908864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63824112776267857006843451155116310971418651444111556362171539608906188657037504023316483253868001538077268283886836887667800029299610630598287856633238855688803844096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogUp - q11EdgeS002G014082P04LogDown) / q11EdgeS002G014082P04LogDown)) + ((q11EdgeS002G014082P04LogK : Rat) * L2.hi))) = N3.frac (1102944354242) 1099511627776 := root129_rup_cert (1102944354242 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082P04LogPositive.lo = N3.frac (551472176207) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G014082P04LogPositive.hi = N3.frac (551472177121) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102944352414 : Int) * 549755813888 = (551472176207 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogK : Rat) * L2.lo))) = q11EdgeS002G014082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102944354242 : Int) * 549755813888 = (551472177121 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082P04LogY * q11EdgeS002G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P04LogY) * q11EdgeS002G014082P04LogP6) / ((1 : Rat) - (q11EdgeS002G014082P04LogY ^ 2))))) + ((q11EdgeS002G014082P04LogUp - q11EdgeS002G014082P04LogDown) / q11EdgeS002G014082P04LogDown)) + ((q11EdgeS002G014082P04LogK : Rat) * L2.hi))) = q11EdgeS002G014082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082P04LogValue : QI := ⟨((551472176207 : Rat) / 549755813888), ((551472177121 : Rat) / 549755813888)⟩
theorem q11EdgeS002G014082P04LogValue_exact : logI q11EdgeS002G014082P04LogArgument = q11EdgeS002G014082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P04LogArgument q11EdgeS002G014082P04LogK q11EdgeS002G014082P04LogPositive q11EdgeS002G014082P04LogValue q11EdgeS002G014082P04LogK_exact q11EdgeS002G014082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04LogArgument = N3.frac (16818896867688497984499865686863428118441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (16818896867688497984499865686863428118441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16818896867688497984499865686863428118440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P04LogPositive.lo = N3.frac (551472176207) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G014082P04LogPositive.hi = N3.frac (551472177121) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G014082P04LogValue.lo = N3.frac (551472176207) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G014082P04LogValue.hi = N3.frac (551472177121) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (551472176207 : Int) * 549755813888 = (551472176207 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G014082P04LogPositive.lo = q11EdgeS002G014082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (551472177121 : Int) * 549755813888 = (551472177121 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G014082P04LogPositive.hi = q11EdgeS002G014082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P04AtanMagnitude : Rat := ((129035487840178822771 : Rat) / 12989986356250000000)
def q11EdgeS002G014082P04AtanReduced : Rat := ((12989986356250000000 : Rat) / 129035487840178822771)
def q11EdgeS002G014082P04AtanRatio : Rat := ((12989986356250000000 : Rat) / 129035487840178822771)
def q11EdgeS002G014082P04AtanDown : Rat := ((6917981093 : Rat) / 68719476736)
def q11EdgeS002G014082P04AtanUp : Rat := ((110687697489 : Rat) / 1099511627776)
def q11EdgeS002G014082P04AtanIndex : Nat := 0
theorem q11EdgeS002G014082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P04AtanArgument = q11EdgeS002G014082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P04AtanArgument = N3.frac (129035487840178822771) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (129035487840178822771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129035487840178822771 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P04AtanMagnitude = N3.frac (129035487840178822771) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129035487840178822771 : Int) * 12989986356250000000 = (129035487840178822771 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082P04AtanArgument = q11EdgeS002G014082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P04AtanMagnitude = q11EdgeS002G014082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P04AtanMagnitude = N3.frac (129035487840178822771) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (129035487840178822771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116045501483928822770 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (129035487840178822771 : Int) = (12989986356250000000 : Int) * 1 * (129035487840178822771 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P04AtanMagnitude) = N3.frac (12989986356250000000) (129035487840178822771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P04AtanReduced = N3.frac (12989986356250000000) (129035487840178822771) := rfl
  have hInt14 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 129035487840178822771 = (12989986356250000000 : Int) * 129035487840178822771 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P04AtanMagnitude) = q11EdgeS002G014082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P04AtanIndex_exact : atIdx q11EdgeS002G014082P04AtanReduced = q11EdgeS002G014082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P04AtanReduced = N3.frac (12989986356250000000) (129035487840178822771) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129035487840178822771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129035487840178822770 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 129035487840178822771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25115596990178822770 rfl
  have hBridge13 : q11EdgeS002G014082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P04AtanIndex]
theorem q11EdgeS002G014082P04AtanRatio_exact : (q11EdgeS002G014082P04AtanReduced - (q11EdgeS002G014082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P04AtanReduced * ((q11EdgeS002G014082P04AtanIndex : Rat) / 4)) = q11EdgeS002G014082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P04AtanReduced = N3.frac (12989986356250000000) (129035487840178822771) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 129035487840178822771) * (129035487840178822771 : Int) = (12989986356250000000 : Int) * 129035487840178822771 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P04AtanReduced - ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (129035487840178822771) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129035487840178822771 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P04AtanReduced * ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P04AtanReduced * ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (129035487840178822771 : Int) = (12989986356250000000 : Int) * 129035487840178822771 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P04AtanReduced - ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P04AtanReduced * ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (129035487840178822771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P04AtanRatio = N3.frac (12989986356250000000) (129035487840178822771) := rfl
  have hInt35 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129035487840178822771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 129035487840178822771 = (12989986356250000000 : Int) * 129035487840178822771 := rfl
  have hBridge38 : ((q11EdgeS002G014082P04AtanReduced - ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P04AtanReduced * ((q11EdgeS002G014082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P04AtanDown_exact : rdn q11EdgeS002G014082P04AtanRatio = q11EdgeS002G014082P04AtanDown := by
  have hBridge1 : q11EdgeS002G014082P04AtanRatio = N3.frac (12989986356250000000) (129035487840178822771) := rfl
  have hInt2 : 0 < (129035487840178822771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110687697488 : Int) * 129035487840178822771 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78252504499586100752 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((110687697488 : Int)+1) * 129035487840178822771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50782983340592722018 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P04AtanRatio) = N3.frac (110687697488) 1099511627776 := root129_rdn_cert (110687697488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110687697488 : Int) * 68719476736 = (6917981093 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P04AtanRatio) = q11EdgeS002G014082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P04AtanUp_exact : rup q11EdgeS002G014082P04AtanRatio = q11EdgeS002G014082P04AtanUp := by
  have hBridge1 : q11EdgeS002G014082P04AtanRatio = N3.frac (12989986356250000000) (129035487840178822771) := rfl
  have hInt2 : 0 < (129035487840178822771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110687697489 : Int)-1) * 129035487840178822771 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78252504499586100751 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (110687697489 : Int) * 129035487840178822771 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50782983340592722019 rfl
  have hBridge5 : (rup q11EdgeS002G014082P04AtanRatio) = N3.frac (110687697489) 1099511627776 := root129_rup_cert (110687697489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P04AtanUp = N3.frac (110687697489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110687697489 : Int) * 1099511627776 = (110687697489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P04AtanRatio) = q11EdgeS002G014082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P04AtanH0 : Rat := ((8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G014082P04AtanH1 : Rat := ((570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G014082P04AtanH2 : Rat := ((72457244566748727884827259520597868646020408148537915400513409598893 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G014082P04AtanH3 : Rat := ((2190515671591611946137696485154358412836834639 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G014082P04AtanH4 : Rat := ((51515305149938148078815 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G014082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P04AtanP1 : Rat := ((47858462403105474649 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G014082P04AtanP2 : Rat := ((2290432423589460243456283367995581673201 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G014082P04AtanP3 : Rat := ((109616574031209935924452081980608765012089762972534708181449 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G014082P04AtanP4 : Rat := ((5246080687029888636710953396880982429247583695978207501620474763547702761586401 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G014082P04AtanP5 : Rat := ((251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G014082P04AtanP6 : Rat := ((12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G014082P04AtanH6_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 6 0 = q11EdgeS002G014082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P04AtanH5_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 5 1 = q11EdgeS002G014082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47858462403105474649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH6)) = q11EdgeS002G014082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P04AtanDown ^ 2) 5 0 q11EdgeS002G014082P04AtanH6 q11EdgeS002G014082P04AtanH5 q11EdgeS002G014082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c36c7ab3af558322 : q11EdgeS002G014082P04AtanH4 = N3.frac (51515305149938148078815) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanH4_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 4 2 = q11EdgeS002G014082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH4 = N3.frac (51515305149938148078815) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c36c7ab3af558322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47858462403105474649 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-47858462403105474649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH5) = N3.frac (-47858462403105474649) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-47858462403105474649 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51515305149938148078815 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH5)) = N3.frac (51515305149938148078815) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51515305149938148078815 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51515305149938148078815 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH5)) = q11EdgeS002G014082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P04AtanDown ^ 2) 4 1 q11EdgeS002G014082P04AtanH5 q11EdgeS002G014082P04AtanH4 q11EdgeS002G014082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_15004538e28a33c0 : q11EdgeS002G014082P04AtanH3 = N3.frac (2190515671591611946137696485154358412836834639) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanH3_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 3 3 = q11EdgeS002G014082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH3 = N3.frac (2190515671591611946137696485154358412836834639) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_15004538e28a33c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P04AtanH4 = N3.frac (51515305149938148078815) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c36c7ab3af558322
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47858462403105474649 : Int) * (51515305149938148078815 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2465443294702820696334231976832768036460935 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH4) = N3.frac (-2465443294702820696334231976832768036460935) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2465443294702820696334231976832768036460935 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2190515671591611946137696485154358412836834639 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH4)) = N3.frac (2190515671591611946137696485154358412836834639) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2190515671591611946137696485154358412836834639 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2190515671591611946137696485154358412836834639 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH4)) = q11EdgeS002G014082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P04AtanDown ^ 2) 3 2 q11EdgeS002G014082P04AtanH4 q11EdgeS002G014082P04AtanH3 q11EdgeS002G014082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba403b31ae0e9de1 : q11EdgeS002G014082P04AtanH2 = N3.frac (72457244566748727884827259520597868646020408148537915400513409598893) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanH2_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 2 4 = q11EdgeS002G014082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH2 = N3.frac (72457244566748727884827259520597868646020408148537915400513409598893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ba403b31ae0e9de1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P04AtanH3 = N3.frac (2190515671591611946137696485154358412836834639) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_15004538e28a33c0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47858462403105474649 : Int) * (2190515671591611946137696485154358412836834639 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-104834711912280499365986732837148190194778592808523739744819566711 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH3) = N3.frac (-104834711912280499365986732837148190194778592808523739744819566711) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-104834711912280499365986732837148190194778592808523739744819566711 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72457244566748727884827259520597868646020408148537915400513409598893 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH3)) = N3.frac (72457244566748727884827259520597868646020408148537915400513409598893) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72457244566748727884827259520597868646020408148537915400513409598893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72457244566748727884827259520597868646020408148537915400513409598893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH3)) = q11EdgeS002G014082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P04AtanDown ^ 2) 2 3 q11EdgeS002G014082P04AtanH3 q11EdgeS002G014082P04AtanH2 q11EdgeS002G014082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_557907e865582f6d : q11EdgeS002G014082P04AtanH1 = N3.frac (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanH1_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 1 5 = q11EdgeS002G014082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH1 = N3.frac (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_557907e865582f6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P04AtanH2 = N3.frac (72457244566748727884827259520597868646020408148537915400513409598893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ba403b31ae0e9de1
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47858462403105474649 : Int) * (72457244566748727884827259520597868646020408148537915400513409598893 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3467692314930362419862268093060905568301067187413103771411769476676020797217115469963557 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH2) = N3.frac (-3467692314930362419862268093060905568301067187413103771411769476676020797217115469963557) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3467692314930362419862268093060905568301067187413103771411769476676020797217115469963557 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH2)) = N3.frac (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH2)) = q11EdgeS002G014082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P04AtanDown ^ 2) 1 4 q11EdgeS002G014082P04AtanH2 q11EdgeS002G014082P04AtanH1 q11EdgeS002G014082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e636516f625ebff3 : q11EdgeS002G014082P04AtanH0 = N3.frac (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanH0_exact : hsum (-q11EdgeS002G014082P04AtanDown ^ 2) 0 6 = q11EdgeS002G014082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge8 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (-47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P04AtanH0 = N3.frac (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e636516f625ebff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P04AtanH1 = N3.frac (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_557907e865582f6d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47858462403105474649 : Int) * (570940645738373209269604228516517164747725786983523509872324123834923198252258933270716123 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-27324341428474696174420893321226272245954886994758788228621559321770619483723970526035067817925266774052065827 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH1) = N3.frac (-27324341428474696174420893321226272245954886994758788228621559321770619483723970526035067817925266774052065827) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-27324341428474696174420893321226272245954886994758788228621559321770619483723970526035067817925266774052065827 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH1)) = N3.frac (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P04AtanDown ^ 2)) * q11EdgeS002G014082P04AtanH1)) = q11EdgeS002G014082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P04AtanDown ^ 2) 0 5 q11EdgeS002G014082P04AtanH1 q11EdgeS002G014082P04AtanH0 q11EdgeS002G014082P04AtanH1_exact hBridge33
theorem q11EdgeS002G014082P04AtanP0_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8304cda2f1b7dcb1 : q11EdgeS002G014082P04AtanP1 = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanP1_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP1 = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8304cda2f1b7dcb1
  have hBridge2 : q11EdgeS002G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge10 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47858462403105474649 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04AtanP0 * (q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47858462403105474649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (47858462403105474649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P04AtanP0 * (q11EdgeS002G014082P04AtanDown ^ 2)) = q11EdgeS002G014082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04AtanDown ^ 2) 0 q11EdgeS002G014082P04AtanP0 q11EdgeS002G014082P04AtanP1 q11EdgeS002G014082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8cfe13fadc46a2a4 : q11EdgeS002G014082P04AtanP2 = N3.frac (2290432423589460243456283367995581673201) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanP2_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP2 = N3.frac (2290432423589460243456283367995581673201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8cfe13fadc46a2a4
  have hBridge2 : q11EdgeS002G014082P04AtanP1 = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8304cda2f1b7dcb1
  have hBridge3 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge10 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47858462403105474649 : Int) * (47858462403105474649 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2290432423589460243456283367995581673201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04AtanP1 * (q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (2290432423589460243456283367995581673201) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2290432423589460243456283367995581673201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2290432423589460243456283367995581673201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P04AtanP1 * (q11EdgeS002G014082P04AtanDown ^ 2)) = q11EdgeS002G014082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04AtanDown ^ 2) 1 q11EdgeS002G014082P04AtanP1 q11EdgeS002G014082P04AtanP2 q11EdgeS002G014082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e5ce51e41ddc055 : q11EdgeS002G014082P04AtanP3 = N3.frac (109616574031209935924452081980608765012089762972534708181449) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanP3_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP3 = N3.frac (109616574031209935924452081980608765012089762972534708181449) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4e5ce51e41ddc055
  have hBridge2 : q11EdgeS002G014082P04AtanP2 = N3.frac (2290432423589460243456283367995581673201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8cfe13fadc46a2a4
  have hBridge3 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge10 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2290432423589460243456283367995581673201 : Int) * (47858462403105474649 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (109616574031209935924452081980608765012089762972534708181449 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04AtanP2 * (q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (109616574031209935924452081980608765012089762972534708181449) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109616574031209935924452081980608765012089762972534708181449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (109616574031209935924452081980608765012089762972534708181449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P04AtanP2 * (q11EdgeS002G014082P04AtanDown ^ 2)) = q11EdgeS002G014082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04AtanDown ^ 2) 2 q11EdgeS002G014082P04AtanP2 q11EdgeS002G014082P04AtanP3 q11EdgeS002G014082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cbf0afa89f97b216 : q11EdgeS002G014082P04AtanP4 = N3.frac (5246080687029888636710953396880982429247583695978207501620474763547702761586401) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanP4_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP4 = N3.frac (5246080687029888636710953396880982429247583695978207501620474763547702761586401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cbf0afa89f97b216
  have hBridge2 : q11EdgeS002G014082P04AtanP3 = N3.frac (109616574031209935924452081980608765012089762972534708181449) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4e5ce51e41ddc055
  have hBridge3 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge10 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109616574031209935924452081980608765012089762972534708181449 : Int) * (47858462403105474649 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (5246080687029888636710953396880982429247583695978207501620474763547702761586401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04AtanP3 * (q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (5246080687029888636710953396880982429247583695978207501620474763547702761586401) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5246080687029888636710953396880982429247583695978207501620474763547702761586401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (5246080687029888636710953396880982429247583695978207501620474763547702761586401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P04AtanP3 * (q11EdgeS002G014082P04AtanDown ^ 2)) = q11EdgeS002G014082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04AtanDown ^ 2) 3 q11EdgeS002G014082P04AtanP3 q11EdgeS002G014082P04AtanP4 q11EdgeS002G014082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cacfec89d1f45da8 : q11EdgeS002G014082P04AtanP5 = N3.frac (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanP5_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP5 = N3.frac (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_cacfec89d1f45da8
  have hBridge2 : q11EdgeS002G014082P04AtanP4 = N3.frac (5246080687029888636710953396880982429247583695978207501620474763547702761586401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cbf0afa89f97b216
  have hBridge3 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge10 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5246080687029888636710953396880982429247583695978207501620474763547702761586401 : Int) * (47858462403105474649 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04AtanP4 * (q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P04AtanP4 * (q11EdgeS002G014082P04AtanDown ^ 2)) = q11EdgeS002G014082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04AtanDown ^ 2) 4 q11EdgeS002G014082P04AtanP4 q11EdgeS002G014082P04AtanP5 q11EdgeS002G014082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e639c2db0fe4173 : q11EdgeS002G014082P04AtanP6 = N3.frac (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanP6_exact : (q11EdgeS002G014082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P04AtanP6 = N3.frac (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_6e639c2db0fe4173
  have hBridge2 : q11EdgeS002G014082P04AtanP5 = N3.frac (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_cacfec89d1f45da8
  have hBridge3 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6917981093 : Int) * (6917981093 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (47858462403105474649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P04AtanDown ^ 2) = (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanDown) := pow_two q11EdgeS002G014082P04AtanDown
  have hBridge10 : (q11EdgeS002G014082P04AtanDown ^ 2) = N3.frac (47858462403105474649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251069355323877663576398245079379811379840471209068882248067477194140634019300596838116259328648249 : Int) * (47858462403105474649 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P04AtanP5 * (q11EdgeS002G014082P04AtanDown ^ 2)) = N3.frac (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P04AtanP5 * (q11EdgeS002G014082P04AtanDown ^ 2)) = q11EdgeS002G014082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P04AtanDown ^ 2) 5 q11EdgeS002G014082P04AtanP5 q11EdgeS002G014082P04AtanP6 q11EdgeS002G014082P04AtanP5_exact hBridge19
def q11EdgeS002G014082P04AtanSeries : QI := ⟨((3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Rat) / (45045 * 2 ^ 468)), ((3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G014082P04AtanShifted : QI := ⟨((3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Rat) / (45045 * 2 ^ 468)), ((3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G014082P04AtanPositive : QI := ⟨((962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767 : Rat) / (859165191650390625 * 2 ^ 468)), ((962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G014082P04AtanValue : QI := ⟨((1616792790021 : Rat) / 1099511627776), ((1616792790023 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f8bac22f3383853b : q11EdgeS002G014082P04AtanSeries.lo = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b1cc10162cc8452 : q11EdgeS002G014082P04AtanSeries.hi = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanSeries_exact : atser q11EdgeS002G014082P04AtanRatio = q11EdgeS002G014082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P04AtanRatio q11EdgeS002G014082P04AtanDown q11EdgeS002G014082P04AtanUp q11EdgeS002G014082P04AtanH0 q11EdgeS002G014082P04AtanP6 q11EdgeS002G014082P04AtanSeries
    q11EdgeS002G014082P04AtanDown_exact q11EdgeS002G014082P04AtanUp_exact q11EdgeS002G014082P04AtanH0_exact q11EdgeS002G014082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04AtanDown = N3.frac (6917981093) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G014082P04AtanUp = N3.frac (110687697489) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P04AtanH0 = N3.frac (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e636516f625ebff3
  have hBridge7 : q11EdgeS002G014082P04AtanP6 = N3.frac (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_6e639c2db0fe4173
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6917981093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6917981093 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6917981093 : Int) * (8110375707882857438462629374553826527610785144972569563772141657037333652538394286075681961585298289231602626013 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (56107425804260098818098881000229787228813254095805500245802933743501964603393243127650800977328245871669472464847083972209 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanH0) = N3.frac (56107425804260098818098881000229787228813254095805500245802933743501964603393243127650800977328245871669472464847083972209) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6917981093 : Int) * (12015793302339728502569980208171339143063290306240001933083142622674776713192647878362270864100101067852164496707739601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) = N3.frac (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) / (13 : Rat)) = N3.frac (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((56107425804260098818098881000229787228813254095805500245802933743501964603393243127650800977328245871669472464847083972209 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanH0) - ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) / (13 : Rat))) = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((56107425804260098818098881000229787228813254095805500245802933743501964603393243127650800977328245871669472464847083972209 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (83125030882982274443532324989513528296202664440938513293352631860686538389863421689116753642389271646790384107350003306485363893 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3444477751756021419269000249294251818300243547523677669294691793027782632096317489768234428405482277253443595202924198817951474501714952078157277 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanH0) + ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) / (13 : Rat))) = N3.frac (3444477751756021419269000249294251818300243547523677669294691793027782632096317489768234428405482277253443595202924198817951474501714952078157277) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((110687697489 : Int) * 68719476736 - (6917981093 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G014082P04AtanUp - q11EdgeS002G014082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3444477751756021419269000249294251818300243547523677669294691793027782632096317489768234428405482277253443595202924198817951474501714952078157277 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanH0) + ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P04AtanUp - q11EdgeS002G014082P04AtanDown)) = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P04AtanSeries.lo = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8bac22f3383853b
  have hBridge52 : q11EdgeS002G014082P04AtanSeries.hi = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b1cc10162cc8452
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanH0) - ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) / (13 : Rat))) = q11EdgeS002G014082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanH0) + ((q11EdgeS002G014082P04AtanDown * q11EdgeS002G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P04AtanUp - q11EdgeS002G014082P04AtanDown)) = q11EdgeS002G014082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2cd96782269953a2 : q11EdgeS002G014082P04AtanShifted.lo = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_675ec64d1dece253 : q11EdgeS002G014082P04AtanShifted.hi = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanShifted_exact : atanS q11EdgeS002G014082P04AtanReduced = q11EdgeS002G014082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P04AtanReduced q11EdgeS002G014082P04AtanRatio q11EdgeS002G014082P04AtanIndex q11EdgeS002G014082P04AtanSeries q11EdgeS002G014082P04AtanShifted
    q11EdgeS002G014082P04AtanIndex_exact q11EdgeS002G014082P04AtanRatio_exact q11EdgeS002G014082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04AtanSeries.lo = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8bac22f3383853b
  have hBridge5 : q11EdgeS002G014082P04AtanSeries.hi = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b1cc10162cc8452
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P04AtanSeries.lo) = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P04AtanSeries.hi) = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P04AtanShifted.lo = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2cd96782269953a2
  have hBridge17 : q11EdgeS002G014082P04AtanShifted.hi = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_675ec64d1dece253
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P04AtanSeries.lo) = q11EdgeS002G014082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P04AtanSeries.hi) = q11EdgeS002G014082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa6d8d50f753bb0b : q11EdgeS002G014082P04AtanPositive.lo = N3.frac (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d15dc0478840c92c : q11EdgeS002G014082P04AtanPositive.hi = N3.frac (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P04AtanPositive_exact : atanP q11EdgeS002G014082P04AtanMagnitude = q11EdgeS002G014082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P04AtanMagnitude q11EdgeS002G014082P04AtanReduced q11EdgeS002G014082P04AtanShifted q11EdgeS002G014082P04AtanPositive
    q11EdgeS002G014082P04AtanReduced_exact q11EdgeS002G014082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04AtanMagnitude = N3.frac (129035487840178822771) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (129035487840178822771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116045501483928822770 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P04AtanShifted.lo = N3.frac (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2cd96782269953a2
  have hBridge24 : q11EdgeS002G014082P04AtanShifted.hi = N3.frac (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_675ec64d1dece253
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3444477751787245145861918275631679235031424848879001246309767707434921195273513893970760529952941189034183837026773445592390580474973987312952797 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P04AtanShifted.hi) = N3.frac (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3444477751755445362804981182132358139288066218772584984830116089130659698357522932057192674893176698150701837550411941456087538978801008506378787 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P04AtanShifted.lo) = N3.frac (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P04AtanPositive.lo = N3.frac (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa6d8d50f753bb0b
  have hBridge46 : q11EdgeS002G014082P04AtanPositive.hi = N3.frac (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d15dc0478840c92c
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P04AtanShifted.hi) = q11EdgeS002G014082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P04AtanShifted.lo) = q11EdgeS002G014082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P04AtanValue_exact : atanI q11EdgeS002G014082P04AtanArgument = q11EdgeS002G014082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P04AtanArgument q11EdgeS002G014082P04AtanMagnitude q11EdgeS002G014082P04AtanPositive q11EdgeS002G014082P04AtanValue
    q11EdgeS002G014082P04AtanMagnitude_exact q11EdgeS002G014082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04AtanArgument = N3.frac (129035487840178822771) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (129035487840178822771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129035487840178822771 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P04AtanPositive.lo = N3.frac (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa6d8d50f753bb0b
  have hBridge10 : q11EdgeS002G014082P04AtanPositive.hi = N3.frac (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d15dc0478840c92c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1616792790021 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 397129269011761168525706589644422605498497077868089203205113898315641286071398730354539545400766863696145594583278236554867023509621993403467819506099596296192 rfl
  have hInt13 : (962873383198466585179167143384543019527619648916704044715838019099224571561146588722834988785430011266413407495331467340101646645850637238833453943518059367767 : Int) * 1099511627776 < ((1616792790021 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 257679737706151079170179228881880679500698423975115637302480622126196648589961458770025972187262732517545361131806963145454299097596950186932180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P04AtanPositive.lo) = N3.frac (1616792790021) 1099511627776 := root129_rdn_cert (1616792790021 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1616792790023 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 409210052267916900186690190524031307679061643777235314408102258232984695305581756336416608038468912500831343619651742928879539409177656058790464283618725330943 rfl
  have hInt17 : (962873383199073117909815019089430056499729422974439020718006306833054958421536561788788682530158711833684680202678534879433938122885173093112305315160111116969 : Int) * 1099511627776 ≤ (1616792790023 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245598954449995347509195628002271977320133858065969526099492262208853239355778432788148909549560683712859612095433456771441783198041287531609535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G014082P04AtanPositive.hi) = N3.frac (1616792790023) 1099511627776 := root129_rup_cert (1616792790023 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P04AtanValue.lo = N3.frac (1616792790021) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082P04AtanValue.hi = N3.frac (1616792790023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616792790021 : Int) * 1099511627776 = (1616792790021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P04AtanPositive.lo) = q11EdgeS002G014082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616792790023 : Int) * 1099511627776 = (1616792790023 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P04AtanPositive.hi) = q11EdgeS002G014082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P04 : EV := ⟨⟨((-158251862997 : Rat) / 274877906944), ((-633007450485 : Rat) / 1099511627776)⟩, ⟨((551472176207 : Rat) / 1099511627776), ((551472177121 : Rat) / 1099511627776)⟩, ⟨((1616792790021 : Rat) / 1099511627776), ((1616792790023 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082P04AtU_exact : edge q11EdgeS002G014082P04U q11EdgeS002G014082Y = q11EdgeS002G014082P04 := by
  refine q11Edge082_exact q11EdgeS002G014082P04U q11EdgeS002G014082Y q11EdgeS002G014082P04LogArgument q11EdgeS002G014082P04AtanArgument q11EdgeS002G014082P04LogValue q11EdgeS002G014082P04AtanValue q11EdgeS002G014082P04
    q11EdgeS002G014082P04LogArgument_exact q11EdgeS002G014082P04AtanArgument_exact q11EdgeS002G014082P04LogValue_exact q11EdgeS002G014082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P04U = N3.frac (129035487840178822771) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (129035487840178822771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129035487840178822771 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P04LogValue.lo = N3.frac (551472176207) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G014082P04LogValue.hi = N3.frac (551472177121) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (551472176207 : Int) * (1099511627776 : Int) = (551472176207 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) = N3.frac (551472176207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (551472177121 : Int) * (1099511627776 : Int) = (551472177121 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) = N3.frac (551472177121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P04AtanValue.lo = N3.frac (1616792790021) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082P04AtanValue.hi = N3.frac (1616792790023) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((551472176207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548039451569 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) - (1 : Rat)) = N3.frac (-548039451569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129035487840178822771 : Int) * (-548039451569 : Int) * (86352197848307851633119723520000 : Int) = (-70716537988869970354306888877699 : Int) * 78536866429483645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) - (1 : Rat))) = N3.frac (-70716537988869970354306888877699) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1616792790021 : Int) * (1079402473103848145413996544 : Int) = (262526453540702014387265625 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.lo) = N3.frac (262526453540702014387265625) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-70716537988869970354306888877699 : Int) * 1079402473103848145413996544 + (262526453540702014387265625 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-49714421705613809203325638877699 : Int) * 86352197848307851633119723520000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.lo)) = N3.frac (-49714421705613809203325638877699) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((551472177121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548039450655 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) - (1 : Rat)) = N3.frac (-548039450655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17270439569661570326623944704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129035487840178822771 : Int) * (-548039450655 : Int) * (17270439569661570326623944704000 : Int) = (-14143307574186306893676688973001 : Int) * 78536866429483645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) - (1 : Rat))) = N3.frac (-14143307574186306893676688973001) (17270439569661570326623944704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1616792790023 : Int) * (1079402473103848145413996544 : Int) = (262526453541026764046171875 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.hi) = N3.frac (262526453541026764046171875) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17270439569661570326623944704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17270439569661570326623944704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14143307574186306893676688973001 : Int) * 1079402473103848145413996544 + (262526453541026764046171875 : Int) * 17270439569661570326623944704000) * (17270439569661570326623944704000 : Int) = (-9942884317529878668937938973001 : Int) * 17270439569661570326623944704000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.hi)) = N3.frac (-9942884317529878668937938973001) (17270439569661570326623944704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-633007451988 : Int) * 86352197848307851633119723520000 ≤ (-49714421705613809203325638877699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39063665322997821728257082392576 rfl
  have hInt80 : (-49714421705613809203325638877699 : Int) * 1099511627776 < ((-633007451988 : Int)+1) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47288532525310029904862641127423 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.lo))) = N3.frac (-633007451988) 1099511627776 := root129_rdn_cert (-633007451988 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17270439569661570326623944704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-633007450485 : Int)-1) * 17270439569661570326623944704000 < (-9942884317529878668937938973001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8261879507680035432402700468223 rfl
  have hInt84 : (-9942884317529878668937938973001 : Int) * 1099511627776 ≤ (-633007450485 : Int) * 17270439569661570326623944704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9008560061981534894221244235776 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.hi))) = N3.frac (-633007450485) 1099511627776 := root129_rup_cert (-633007450485 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P04.g.lo = N3.frac (-158251862997) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-633007451988 : Int) * 274877906944 = (-158251862997 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.lo))) = q11EdgeS002G014082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P04.g.hi = N3.frac (-633007450485) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-633007450485 : Int) * 1099511627776 = (-633007450485 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P04AtanValue.hi))) = q11EdgeS002G014082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P04.l.lo = N3.frac (551472176207) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (551472176207 : Int) * 1099511627776 = (551472176207 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.lo) = q11EdgeS002G014082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P04.l.hi = N3.frac (551472177121) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (551472177121 : Int) * 1099511627776 = (551472177121 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P04LogValue.hi) = q11EdgeS002G014082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P04.a.lo = N3.frac (1616792790021) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1616792790021 : Int) * 1099511627776 = (1616792790021 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082P04AtanValue.lo = q11EdgeS002G014082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P04.a.hi = N3.frac (1616792790023) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1616792790023 : Int) * 1099511627776 = (1616792790023 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082P04AtanValue.hi = q11EdgeS002G014082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P04_exact : edge (q11EdgeS002G014082X - pinnedEdge 4) q11EdgeS002G014082Y = q11EdgeS002G014082P04 := by
  rw [q11EdgeS002G014082P04U_exact]
  exact q11EdgeS002G014082P04AtU_exact

end Li2Lean.P0.Q11Data
end
