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
def q11EdgeS002G014082P00U : Rat := ((168303921054920645271 : Rat) / 78536866429483645000)
def q11EdgeS002G014082P00LogArgument : Rat := ((28494949587996522040849154958983014663441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082P00AtanArgument : Rat := ((168303921054920645271 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082P00U_exact : q11EdgeS002G014082X - pinnedEdge 0 = q11EdgeS002G014082P00U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (8 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (168303921054920645271 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 0) = N3.frac (168303921054920645271) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P00U = N3.frac (168303921054920645271) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168303921054920645271 : Int) * 78536866429483645000 = (168303921054920645271 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 0) = q11EdgeS002G014082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P00LogArgument_exact : q11EdgeS002G014082P00U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P00LogArgument := by
  have hBridge1 : q11EdgeS002G014082P00U = N3.frac (168303921054920645271) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168303921054920645271 : Int) * (168303921054920645271 : Int) * (6168039388562555137569341322486025000000 : Int) = (28326209842460960888935092458983014663441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082P00U * q11EdgeS002G014082P00U) = N3.frac (28326209842460960888935092458983014663441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00U ^ 2) = (q11EdgeS002G014082P00U * q11EdgeS002G014082P00U) := pow_two q11EdgeS002G014082P00U
  have hBridge8 : (q11EdgeS002G014082P00U ^ 2) = N3.frac (28326209842460960888935092458983014663441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28326209842460960888935092458983014663441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (28494949587996522040849154958983014663441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P00U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (28494949587996522040849154958983014663441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P00LogArgument = N3.frac (28494949587996522040849154958983014663441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28494949587996522040849154958983014663441 : Int) * 6168039388562555137569341322486025000000 = (28494949587996522040849154958983014663441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P00U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P00AtanArgument_exact : q11EdgeS002G014082P00U / q11EdgeS002G014082Y = q11EdgeS002G014082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P00U = N3.frac (168303921054920645271) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168303921054920645271 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (168303921054920645271 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P00U / q11EdgeS002G014082Y) = N3.frac (168303921054920645271) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P00AtanArgument = N3.frac (168303921054920645271) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168303921054920645271 : Int) * 12989986356250000000 = (168303921054920645271 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P00U / q11EdgeS002G014082Y) = q11EdgeS002G014082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P00LogK : Int := 2
def q11EdgeS002G014082P00LogDown : Rat := ((158734234815 : Rat) / 137438953472)
def q11EdgeS002G014082P00LogUp : Rat := ((1269873878521 : Rat) / 1099511627776)
def q11EdgeS002G014082P00LogY : Rat := ((21295281343 : Rat) / 296173188287)
theorem q11EdgeS002G014082P00LogK_exact : logRed q11EdgeS002G014082P00LogArgument = q11EdgeS002G014082P00LogK := by
  have hBridge1 : q11EdgeS002G014082P00LogArgument = N3.frac (28494949587996522040849154958983014663441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1209711248893299365841725714008589946161 : Int) * 28494949587996522040849154958983014663441 + (-5588592886933585718862210528577188730309 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P00LogArgument.num = (28494949587996522040849154958983014663441 : Int) ∧ q11EdgeS002G014082P00LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (1209711248893299365841725714008589946161) (-5588592886933585718862210528577188730309) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28494949587996522040849154958983014663441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28494949587996522040849154958983014663441 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28494949587996522040849154958983014663441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (28494949587996522040849154958983014663441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (28494949587996522040849154958983014663441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P00LogArgument / pow2z (2 : Int)) = N3.frac (28494949587996522040849154958983014663441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (28494949587996522040849154958983014663441 : Int) * 3 ≤ (4 : Int) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13203781453011316078561996282827356009677 rfl
  have hBridge42 : (q11EdgeS002G014082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24672157554250220550277365289944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24672157554250220550277365289944099999999 rfl
  have hInt45 : (2 : Int) * 24672157554250220550277365289944100000000 ≤ (28494949587996522040849154958983014663441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36140533655489125021992734297060843990323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28494949587996522040849154958983014663441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G014082P00LogDown_exact : rdn (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK) = q11EdgeS002G014082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogArgument = N3.frac (28494949587996522040849154958983014663441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28494949587996522040849154958983014663441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (28494949587996522040849154958983014663441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK) = N3.frac (28494949587996522040849154958983014663441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24672157554250220550277365289944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1269873878520 : Int) * 24672157554250220550277365289944100000000 ≤ (28494949587996522040849154958983014663441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20871619014589411717338345144958707337216 rfl
  have hInt18 : (28494949587996522040849154958983014663441 : Int) * 1099511627776 < ((1269873878520 : Int)+1) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3800538539660808832939020144985392662783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK)) = N3.frac (1269873878520) 1099511627776 := root129_rdn_cert (1269873878520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P00LogDown = N3.frac (158734234815) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269873878520 : Int) * 137438953472 = (158734234815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK)) = q11EdgeS002G014082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P00LogUp_exact : rup (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK) = q11EdgeS002G014082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogArgument = N3.frac (28494949587996522040849154958983014663441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24672157554250220550277365289944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28494949587996522040849154958983014663441 : Int) * 1 * (24672157554250220550277365289944100000000 : Int) = (28494949587996522040849154958983014663441 : Int) * 6168039388562555137569341322486025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK) = N3.frac (28494949587996522040849154958983014663441) (24672157554250220550277365289944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24672157554250220550277365289944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1269873878521 : Int)-1) * 24672157554250220550277365289944100000000 < (28494949587996522040849154958983014663441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20871619014589411717338345144958707337215 rfl
  have hInt18 : (28494949587996522040849154958983014663441 : Int) * 1099511627776 ≤ (1269873878521 : Int) * 24672157554250220550277365289944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3800538539660808832939020144985392662784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK)) = N3.frac (1269873878521) 1099511627776 := root129_rup_cert (1269873878521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P00LogUp = N3.frac (1269873878521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269873878521 : Int) * 1099511627776 = (1269873878521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P00LogArgument / pow2z q11EdgeS002G014082P00LogK)) = q11EdgeS002G014082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P00LogY_exact : logCoordinate q11EdgeS002G014082P00LogDown = q11EdgeS002G014082P00LogY := by
  have hBridge1 : q11EdgeS002G014082P00LogDown = N3.frac (158734234815) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((158734234815 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (21295281343 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P00LogDown - (1 : Rat)) = N3.frac (21295281343) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((158734234815 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (296173188287 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P00LogDown + (1 : Rat)) = N3.frac (296173188287) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21295281343 : Int) * 137438953472 * (296173188287 : Int) = (21295281343 : Int) * 137438953472 * (296173188287 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P00LogDown - (1 : Rat)) / (q11EdgeS002G014082P00LogDown + (1 : Rat))) = N3.frac (21295281343) (296173188287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P00LogDown = ((q11EdgeS002G014082P00LogDown - (1 : Rat)) / (q11EdgeS002G014082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P00LogDown = N3.frac (21295281343) (296173188287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt23 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21295281343 : Int) * 296173188287 = (21295281343 : Int) * 296173188287 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P00LogDown = q11EdgeS002G014082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P00LogH0 : Rat := ((2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596 : Rat) / 2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255)
def q11EdgeS002G014082P00LogH1 : Rat := ((9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509 : Rat) / 29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895)
def q11EdgeS002G014082P00LogH2 : Rat := ((67068233400963152636848640442700737976630798964341612916966854055613856 : Rat) / 334102435936910749175351021690730767672918974136476264306503718505977455)
def q11EdgeS002G014082P00LogH3 : Rat := ((764835956978724483080866713819333559187831366639 : Rat) / 5332319908754829274801364332813726150703209755573)
def q11EdgeS002G014082P00LogH4 : Rat := ((968985533128252008890900 : Rat) / 8684137188548588645442531)
def q11EdgeS002G014082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P00LogP1 : Rat := ((453489007477523883649 : Rat) / 87718557460086753994369)
def q11EdgeS002G014082P00LogP2 : Rat := ((205652279902949712857566152541223689555201 : Rat) / 7694545322878541522079890812141018976483708161)
def q11EdgeS002G014082P00LogP3 : Rat := ((93261048298678597035240546647224436276680259982647298886808449 : Rat) / 674954416034163129647173781193395490248321159871669220821219633345409)
def q11EdgeS002G014082P00LogP4 : Rat := ((42292860229281174358426347276289752063142867113407640043339708448848588021226150401 : Rat) / 59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921)
def q11EdgeS002G014082P00LogP5 : Rat := ((19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249 : Rat) / 5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849)
def q11EdgeS002G014082P00LogP6 : Rat := ((8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601 : Rat) / 455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281)
theorem q11EdgeS002G014082P00LogH6_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 6 0 = q11EdgeS002G014082P00LogH6 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P00LogH5_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 5 1 = q11EdgeS002G014082P00LogH5 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453489007477523883649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87718557460086753994369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH6)) = q11EdgeS002G014082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 5 0 q11EdgeS002G014082P00LogH6 q11EdgeS002G014082P00LogH5 q11EdgeS002G014082P00LogH6_exact hBridge32
theorem q11EdgeS002G014082P00LogH4_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 4 2 = q11EdgeS002G014082P00LogH4 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH4 = N3.frac (968985533128252008890900) (8684137188548588645442531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (964904132060954293938059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453489007477523883649 : Int) * (1 : Int) * (964904132060954293938059 : Int) = (453489007477523883649 : Int) * 87718557460086753994369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH5) = N3.frac (453489007477523883649) (964904132060954293938059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (964904132060954293938059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8684137188548588645442531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 964904132060954293938059 + (453489007477523883649 : Int) * 9) * (8684137188548588645442531 : Int) = (968985533128252008890900 : Int) * 9 * 964904132060954293938059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH5)) = N3.frac (968985533128252008890900) (8684137188548588645442531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8684137188548588645442531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8684137188548588645442531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (968985533128252008890900 : Int) * 8684137188548588645442531 = (968985533128252008890900 : Int) * 8684137188548588645442531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH5)) = q11EdgeS002G014082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 4 1 q11EdgeS002G014082P00LogH5 q11EdgeS002G014082P00LogH4 q11EdgeS002G014082P00LogH5_exact hBridge32
theorem q11EdgeS002G014082P00LogH3_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 3 3 = q11EdgeS002G014082P00LogH3 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH3 = N3.frac (764835956978724483080866713819333559187831366639) (5332319908754829274801364332813726150703209755573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P00LogH4 = N3.frac (968985533128252008890900) (8684137188548588645442531) := rfl
  have hInt19 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8684137188548588645442531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (761759986964975610685909190401960878671887107939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453489007477523883649 : Int) * (968985533128252008890900 : Int) * (761759986964975610685909190401960878671887107939 : Int) = (439424287678410342136789059624668645134894100 : Int) * 87718557460086753994369 * 8684137188548588645442531 := rfl
  have hBridge23 : ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH4) = N3.frac (439424287678410342136789059624668645134894100) (761759986964975610685909190401960878671887107939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761759986964975610685909190401960878671887107939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5332319908754829274801364332813726150703209755573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 761759986964975610685909190401960878671887107939 + (439424287678410342136789059624668645134894100 : Int) * 7) * (5332319908754829274801364332813726150703209755573 : Int) = (764835956978724483080866713819333559187831366639 : Int) * 7 * 761759986964975610685909190401960878671887107939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH4)) = N3.frac (764835956978724483080866713819333559187831366639) (5332319908754829274801364332813726150703209755573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5332319908754829274801364332813726150703209755573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5332319908754829274801364332813726150703209755573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (764835956978724483080866713819333559187831366639 : Int) * 5332319908754829274801364332813726150703209755573 = (764835956978724483080866713819333559187831366639 : Int) * 5332319908754829274801364332813726150703209755573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH4)) = q11EdgeS002G014082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 3 2 q11EdgeS002G014082P00LogH4 q11EdgeS002G014082P00LogH3 q11EdgeS002G014082P00LogH4_exact hBridge32
theorem q11EdgeS002G014082P00LogH2_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 2 4 = q11EdgeS002G014082P00LogH2 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH2 = N3.frac (67068233400963152636848640442700737976630798964341612916966854055613856) (334102435936910749175351021690730767672918974136476264306503718505977455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P00LogH3 = N3.frac (764835956978724483080866713819333559187831366639) (5332319908754829274801364332813726150703209755573) := rfl
  have hInt19 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5332319908754829274801364332813726150703209755573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66820487187382149835070204338146153534583794827295252861300743701195491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453489007477523883649 : Int) * (764835956978724483080866713819333559187831366639 : Int) * (66820487187382149835070204338146153534583794827295252861300743701195491 : Int) = (49549242716200560355687220910916888409400827409272011133222070883673 : Int) * 87718557460086753994369 * 5332319908754829274801364332813726150703209755573 := rfl
  have hBridge23 : ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH3) = N3.frac (49549242716200560355687220910916888409400827409272011133222070883673) (66820487187382149835070204338146153534583794827295252861300743701195491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66820487187382149835070204338146153534583794827295252861300743701195491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334102435936910749175351021690730767672918974136476264306503718505977455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66820487187382149835070204338146153534583794827295252861300743701195491 + (49549242716200560355687220910916888409400827409272011133222070883673 : Int) * 5) * (334102435936910749175351021690730767672918974136476264306503718505977455 : Int) = (67068233400963152636848640442700737976630798964341612916966854055613856 : Int) * 5 * 66820487187382149835070204338146153534583794827295252861300743701195491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH3)) = N3.frac (67068233400963152636848640442700737976630798964341612916966854055613856) (334102435936910749175351021690730767672918974136476264306503718505977455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334102435936910749175351021690730767672918974136476264306503718505977455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334102435936910749175351021690730767672918974136476264306503718505977455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67068233400963152636848640442700737976630798964341612916966854055613856 : Int) * 334102435936910749175351021690730767672918974136476264306503718505977455 = (67068233400963152636848640442700737976630798964341612916966854055613856 : Int) * 334102435936910749175351021690730767672918974136476264306503718505977455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH3)) = q11EdgeS002G014082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 2 3 q11EdgeS002G014082P00LogH3 q11EdgeS002G014082P00LogH2 q11EdgeS002G014082P00LogH3_exact hBridge32
theorem q11EdgeS002G014082P00LogH1_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 1 5 = q11EdgeS002G014082P00LogH1 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH1 = N3.frac (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509) (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P00LogH2 = N3.frac (67068233400963152636848640442700737976630798964341612916966854055613856) (334102435936910749175351021690730767672918974136476264306503718505977455) := rfl
  have hInt19 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334102435936910749175351021690730767672918974136476264306503718505977455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453489007477523883649 : Int) * (67068233400963152636848640442700737976630798964341612916966854055613856 : Int) * (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) = (30414706598273696215979425627955135791973553280834987776171846164044925846923506747816240544 : Int) * 87718557460086753994369 * 334102435936910749175351021690730767672918974136476264306503718505977455 := rfl
  have hBridge23 : ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH2) = N3.frac (30414706598273696215979425627955135791973553280834987776171846164044925846923506747816240544) (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 + (30414706598273696215979425627955135791973553280834987776171846164044925846923506747816240544 : Int) * 3) * (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) = (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509 : Int) * 3 * 29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH2)) = N3.frac (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509) (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509 : Int) * 29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 = (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509 : Int) * 29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH2)) = q11EdgeS002G014082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 1 4 q11EdgeS002G014082P00LogH2 q11EdgeS002G014082P00LogH1 q11EdgeS002G014082P00LogH2_exact hBridge32
theorem q11EdgeS002G014082P00LogH0_exact : hsum (q11EdgeS002G014082P00LogY ^ 2) 0 6 = q11EdgeS002G014082P00LogH0 := by
  have hBridge1 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt2 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge6 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge8 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P00LogH0 = N3.frac (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596) (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P00LogH1 = N3.frac (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509) (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895) := rfl
  have hInt19 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453489007477523883649 : Int) * (9799409281360560098641184809035050858270710077478481165246912713477844032236059983155786557509 : Int) * (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) = (4443924388870235985597963753313794939660841960228269635878471371505347695626859699142615684967373523492005963270341 : Int) * 87718557460086753994369 * 29306983724286859207275616150221287167436209572592938532412222601941397319167409429223910950895 := rfl
  have hBridge23 : ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH1) = N3.frac (4443924388870235985597963753313794939660841960228269635878471371505347695626859699142615684967373523492005963270341) (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 + (4443924388870235985597963753313794939660841960228269635878471371505347695626859699142615684967373523492005963270341 : Int) * 1) * (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) = (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596 : Int) * 1 * 2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH1)) = N3.frac (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596) (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596 : Int) * 2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 = (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596 : Int) * 2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P00LogY ^ 2) * q11EdgeS002G014082P00LogH1)) = q11EdgeS002G014082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 0 5 q11EdgeS002G014082P00LogH1 q11EdgeS002G014082P00LogH0 q11EdgeS002G014082P00LogH1_exact hBridge32
theorem q11EdgeS002G014082P00LogP0_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P00LogP0 := by
  have hBridge1 : q11EdgeS002G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P00LogP1_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P00LogP1 := by
  have hBridge1 : q11EdgeS002G014082P00LogP1 = N3.frac (453489007477523883649) (87718557460086753994369) := rfl
  have hBridge2 : q11EdgeS002G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt4 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge8 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge10 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (453489007477523883649 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 1 * 87718557460086753994369 := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogP0 * (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (453489007477523883649 : Int) * 87718557460086753994369 = (453489007477523883649 : Int) * 87718557460086753994369 := rfl
  have hBridge19 : (q11EdgeS002G014082P00LogP0 * (q11EdgeS002G014082P00LogY ^ 2)) = q11EdgeS002G014082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 0 q11EdgeS002G014082P00LogP0 q11EdgeS002G014082P00LogP1 q11EdgeS002G014082P00LogP0_exact hBridge19
theorem q11EdgeS002G014082P00LogP2_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P00LogP2 := by
  have hBridge1 : q11EdgeS002G014082P00LogP2 = N3.frac (205652279902949712857566152541223689555201) (7694545322878541522079890812141018976483708161) := rfl
  have hBridge2 : q11EdgeS002G014082P00LogP1 = N3.frac (453489007477523883649) (87718557460086753994369) := rfl
  have hBridge3 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt4 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge8 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge10 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge9.trans hBridge8
  have hInt11 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7694545322878541522079890812141018976483708161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453489007477523883649 : Int) * (453489007477523883649 : Int) * (7694545322878541522079890812141018976483708161 : Int) = (205652279902949712857566152541223689555201 : Int) * 87718557460086753994369 * 87718557460086753994369 := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogP1 * (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (205652279902949712857566152541223689555201) (7694545322878541522079890812141018976483708161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7694545322878541522079890812141018976483708161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7694545322878541522079890812141018976483708161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205652279902949712857566152541223689555201 : Int) * 7694545322878541522079890812141018976483708161 = (205652279902949712857566152541223689555201 : Int) * 7694545322878541522079890812141018976483708161 := rfl
  have hBridge19 : (q11EdgeS002G014082P00LogP1 * (q11EdgeS002G014082P00LogY ^ 2)) = q11EdgeS002G014082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 1 q11EdgeS002G014082P00LogP1 q11EdgeS002G014082P00LogP2 q11EdgeS002G014082P00LogP1_exact hBridge19
theorem q11EdgeS002G014082P00LogP3_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P00LogP3 := by
  have hBridge1 : q11EdgeS002G014082P00LogP3 = N3.frac (93261048298678597035240546647224436276680259982647298886808449) (674954416034163129647173781193395490248321159871669220821219633345409) := rfl
  have hBridge2 : q11EdgeS002G014082P00LogP2 = N3.frac (205652279902949712857566152541223689555201) (7694545322878541522079890812141018976483708161) := rfl
  have hBridge3 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt4 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge8 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge10 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge9.trans hBridge8
  have hInt11 : (7694545322878541522079890812141018976483708161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674954416034163129647173781193395490248321159871669220821219633345409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205652279902949712857566152541223689555201 : Int) * (453489007477523883649 : Int) * (674954416034163129647173781193395490248321159871669220821219633345409 : Int) = (93261048298678597035240546647224436276680259982647298886808449 : Int) * 7694545322878541522079890812141018976483708161 * 87718557460086753994369 := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogP2 * (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (93261048298678597035240546647224436276680259982647298886808449) (674954416034163129647173781193395490248321159871669220821219633345409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674954416034163129647173781193395490248321159871669220821219633345409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674954416034163129647173781193395490248321159871669220821219633345409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93261048298678597035240546647224436276680259982647298886808449 : Int) * 674954416034163129647173781193395490248321159871669220821219633345409 = (93261048298678597035240546647224436276680259982647298886808449 : Int) * 674954416034163129647173781193395490248321159871669220821219633345409 := rfl
  have hBridge19 : (q11EdgeS002G014082P00LogP2 * (q11EdgeS002G014082P00LogY ^ 2)) = q11EdgeS002G014082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 2 q11EdgeS002G014082P00LogP2 q11EdgeS002G014082P00LogP3 q11EdgeS002G014082P00LogP2_exact hBridge19
theorem q11EdgeS002G014082P00LogP4_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P00LogP4 := by
  have hBridge1 : q11EdgeS002G014082P00LogP4 = N3.frac (42292860229281174358426347276289752063142867113407640043339708448848588021226150401) (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921) := rfl
  have hBridge2 : q11EdgeS002G014082P00LogP3 = N3.frac (93261048298678597035240546647224436276680259982647298886808449) (674954416034163129647173781193395490248321159871669220821219633345409) := rfl
  have hBridge3 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt4 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge8 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge10 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge9.trans hBridge8
  have hInt11 : (674954416034163129647173781193395490248321159871669220821219633345409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93261048298678597035240546647224436276680259982647298886808449 : Int) * (453489007477523883649 : Int) * (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 : Int) = (42292860229281174358426347276289752063142867113407640043339708448848588021226150401 : Int) * 674954416034163129647173781193395490248321159871669220821219633345409 * 87718557460086753994369 := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogP3 * (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (42292860229281174358426347276289752063142867113407640043339708448848588021226150401) (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42292860229281174358426347276289752063142867113407640043339708448848588021226150401 : Int) * 59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 = (42292860229281174358426347276289752063142867113407640043339708448848588021226150401 : Int) * 59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 := rfl
  have hBridge19 : (q11EdgeS002G014082P00LogP3 * (q11EdgeS002G014082P00LogY ^ 2)) = q11EdgeS002G014082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 3 q11EdgeS002G014082P00LogP3 q11EdgeS002G014082P00LogP4 q11EdgeS002G014082P00LogP3_exact hBridge19
theorem q11EdgeS002G014082P00LogP5_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P00LogP5 := by
  have hBridge1 : q11EdgeS002G014082P00LogP5 = N3.frac (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249) (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849) := rfl
  have hBridge2 : q11EdgeS002G014082P00LogP4 = N3.frac (42292860229281174358426347276289752063142867113407640043339708448848588021226150401) (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921) := rfl
  have hBridge3 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt4 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge8 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge10 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge9.trans hBridge8
  have hInt11 : (59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42292860229281174358426347276289752063142867113407640043339708448848588021226150401 : Int) * (453489007477523883649 : Int) * (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 : Int) = (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249 : Int) * 59206027725832038802577002323679368015022645601197855621034793135235146099328099857018001921 * 87718557460086753994369 := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogP4 * (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249) (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249 : Int) * 5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 = (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249 : Int) * 5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 := rfl
  have hBridge19 : (q11EdgeS002G014082P00LogP4 * (q11EdgeS002G014082P00LogY ^ 2)) = q11EdgeS002G014082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 4 q11EdgeS002G014082P00LogP4 q11EdgeS002G014082P00LogP5 q11EdgeS002G014082P00LogP4_exact hBridge19
theorem q11EdgeS002G014082P00LogP6_exact : (q11EdgeS002G014082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P00LogP6 := by
  have hBridge1 : q11EdgeS002G014082P00LogP6 = N3.frac (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601) (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281) := rfl
  have hBridge2 : q11EdgeS002G014082P00LogP5 = N3.frac (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249) (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849) := rfl
  have hBridge3 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hInt4 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge8 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge10 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge9.trans hBridge8
  have hInt11 : (5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19179347208762362950907309276201059586889915727003479246194699740101280729807497282048073193403298693249 : Int) * (453489007477523883649 : Int) * (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 : Int) = (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601 : Int) * 5193467345051887181408738064974340716604527461178027096426418287678539841167014064420643388051308090103786065182849 * 87718557460086753994369 := rfl
  have hBridge15 : (q11EdgeS002G014082P00LogP5 * (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601) (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601 : Int) * 455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 = (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601 : Int) * 455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 := rfl
  have hBridge19 : (q11EdgeS002G014082P00LogP5 * (q11EdgeS002G014082P00LogY ^ 2)) = q11EdgeS002G014082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00LogY ^ 2) 5 q11EdgeS002G014082P00LogP5 q11EdgeS002G014082P00LogP6 q11EdgeS002G014082P00LogP5_exact hBridge19
def q11EdgeS002G014082P00LogPositive : QI := ⟨((1682633047729 : Rat) / 1099511627776), ((1682633047731 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P00LogPositive_exact : logPos q11EdgeS002G014082P00LogArgument q11EdgeS002G014082P00LogK = q11EdgeS002G014082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P00LogArgument q11EdgeS002G014082P00LogK q11EdgeS002G014082P00LogDown q11EdgeS002G014082P00LogUp q11EdgeS002G014082P00LogY q11EdgeS002G014082P00LogH0 q11EdgeS002G014082P00LogP6 q11EdgeS002G014082P00LogPositive
    q11EdgeS002G014082P00LogDown_exact q11EdgeS002G014082P00LogUp_exact q11EdgeS002G014082P00LogY_exact q11EdgeS002G014082P00LogH0_exact q11EdgeS002G014082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00LogDown = N3.frac (158734234815) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G014082P00LogUp = N3.frac (1269873878521) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P00LogY = N3.frac (21295281343) (296173188287) := rfl
  have hBridge7 : q11EdgeS002G014082P00LogH0 = N3.frac (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596) (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255) := rfl
  have hBridge8 : q11EdgeS002G014082P00LogP6 = N3.frac (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601) (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (158734234815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158734234814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (296173188287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296173188286 rfl
  have hInt15 : (0 : Int) * 296173188287 ≤ (21295281343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21295281343 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G014082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21295281343 : Int) * (2575210260189554390782923305915612449658901935243351682366955523772382569073298821587361092770364878124866108228780596 : Int) * (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) = (54839827008116793261523317839464623331639741095454341246296690045100811501845029194813216323476843372434930058937370201639220428 : Int) * 296173188287 * 2570766335800684154797325342162298654719241093283123412731077052400877221377671961888218477085397504601374102265510255 := rfl
  have hBridge21 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0) = N3.frac (54839827008116793261523317839464623331639741095454341246296690045100811501845029194813216323476843372434930058937370201639220428) (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (54839827008116793261523317839464623331639741095454341246296690045100811501845029194813216323476843372434930058937370201639220428 : Int) * (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) = (109679654016233586523046635678929246663279482190908682492593380090201623003690058389626432646953686744869860117874740403278440856 : Int) * 1 * 761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) = N3.frac (109679654016233586523046635678929246663279482190908682492593380090201623003690058389626432646953686744869860117874740403278440856) (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (134925683518211526613434559670766371085661379674718959981194289372814627599433893862357536446537509801321803028453032885175482561678123593096637107647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21295281343 : Int) * (8697623129768462038561356951765677498198831284253027012294967584779751902281251762287660777020388714957239293270829217785601 : Int) * (134925683518211526613434559670766371085661379674718959981194289372814627599433893862357536446537509801321803028453032885175482561678123593096637107647 : Int) = (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * 296173188287 * 455563463724018166440648050499089676518667998110150485747484677658554713978460099333973093937481038429666175586220993413927993549101377281 := rfl
  have hBridge31 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) = N3.frac (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143) (134925683518211526613434559670766371085661379674718959981194289372814627599433893862357536446537509801321803028453032885175482561678123593096637107647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (296173188287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21295281343 : Int) * (21295281343 : Int) * (87718557460086753994369 : Int) = (453489007477523883649 : Int) * 296173188287 * 296173188287 := rfl
  have hBridge36 : (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) = N3.frac (453489007477523883649) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G014082P00LogY ^ 2) = (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogY) := pow_two q11EdgeS002G014082P00LogY
  have hBridge38 : (q11EdgeS002G014082P00LogY ^ 2) = N3.frac (453489007477523883649) (87718557460086753994369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87718557460086753994369 - (453489007477523883649 : Int) * 1) * (87718557460086753994369 : Int) = (87265068452609230110720 : Int) * 1 * 87718557460086753994369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2)) = N3.frac (87265068452609230110720) (87718557460086753994369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (134925683518211526613434559670766371085661379674718959981194289372814627599433893862357536446537509801321803028453032885175482561678123593096637107647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87718557460086753994369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (134228142244465188679461904776139878382408023274806574265396980160519461892613794120695347740097536620654199541226794131745679788456380307210617487360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87265068452609230110720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * 87718557460086753994369 * (134228142244465188679461904776139878382408023274806574265396980160519461892613794120695347740097536620654199541226794131745679788456380307210617487360 : Int) = (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * 134925683518211526613434559670766371085661379674718959981194289372814627599433893862357536446537509801321803028453032885175482561678123593096637107647 * (87265068452609230110720 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))) = N3.frac (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143) (134228142244465188679461904776139878382408023274806574265396980160519461892613794120695347740097536620654199541226794131745679788456380307210617487360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (134228142244465188679461904776139878382408023274806574265396980160519461892613794120695347740097536620654199541226794131745679788456380307210617487360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * (67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 : Int) = (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * 1 * 134228142244465188679461904776139878382408023274806574265396980160519461892613794120695347740097536620654199541226794131745679788456380307210617487360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2)))) = N3.frac (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143) (67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G014082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G014082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G014082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G014082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1269873878521 : Int) * 137438953472 - (158734234815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G014082P00LogUp - q11EdgeS002G014082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1269873878520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (158734234815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1269873878520 : Int) = (1 : Int) * 1099511627776 * (158734234815 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G014082P00LogUp - q11EdgeS002G014082P00LogDown) / q11EdgeS002G014082P00LogDown) = N3.frac (1) (1269873878520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((109679654016233586523046635678929246663279482190908682492593380090201623003690058389626432646953686744869860117874740403278440856 : Int) * 67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 - (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * 761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185) * (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 : Int) = (63808016770566249525112816354288670814700873556795808415251296151681350789176870878740366629156414603567780433660202380325945585564768562552453352365 : Int) * 761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 * 67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) = N3.frac (63808016770566249525112816354288670814700873556795808415251296151681350789176870878740366629156414603567780433660202380325945585564768562552453352365) (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G014082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((63808016770566249525112816354288670814700873556795808415251296151681350789176870878740366629156414603567780433660202380325945585564768562552453352365 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288) * (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 : Int) = (323234120307444791360922443629969297448989738219311891497187085841907759850488355401909767730480524170999326460964448486653414780786253827060522444001461430384165521 : Int) * 442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogK : Rat) * L2.lo)) = N3.frac (323234120307444791360922443629969297448989738219311891497187085841907759850488355401909767730480524170999326460964448486653414780786253827060522444001461430384165521) (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2214764347033675613211121428806307993309732384034308475379050172648571121228127602991473237711609354240794292430242103173803716509530275068975188541440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((109679654016233586523046635678929246663279482190908682492593380090201623003690058389626432646953686744869860117874740403278440856 : Int) * 67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 + (185218331563803597559579411255698982935148487951958215826200054820950021448818699792130293543995166932236642964776794887648992749342143 : Int) * 761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185) * (2214764347033675613211121428806307993309732384034308475379050172648571121228127602991473237711609354240794292430242103173803716509530275068975188541440 : Int) = (319040083852843472035447292808882286314647243916852761876461310000651283149502537095117455179968353617212805849318539520065403196286427646283723343263 : Int) * 761392062014977097082205692888231179176888593442690241518259296737029974691058619506040019060805830108542720869208562020244383185 * 67114071122232594339730952388069939191204011637403287132698490080259730946306897060347673870048768310327099770613397065872839894228190153605308743680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) = N3.frac (319040083852843472035447292808882286314647243916852761876461310000651283149502537095117455179968353617212805849318539520065403196286427646283723343263) (2214764347033675613211121428806307993309732384034308475379050172648571121228127602991473237711609354240794292430242103173803716509530275068975188541440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2214764347033675613211121428806307993309732384034308475379050172648571121228127602991473237711609354240794292430242103173803716509530275068975188541440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1269873878520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((319040083852843472035447292808882286314647243916852761876461310000651283149502537095117455179968353617212805849318539520065403196286427646283723343263 : Int) * 1269873878520 + (1 : Int) * 2214764347033675613211121428806307993309732384034308475379050172648571121228127602991473237711609354240794292430242103173803716509530275068975188541440) * (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 : Int) = (63808016770917510834373547147819880246876112537808125997465253428138711570309414432726936846596054676118121455274089036423972102433833509598853182547 : Int) * 2214764347033675613211121428806307993309732384034308475379050172648571121228127602991473237711609354240794292430242103173803716509530275068975188541440 * 1269873878520 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogUp - q11EdgeS002G014082P00LogDown) / q11EdgeS002G014082P00LogDown)) = N3.frac (63808016770917510834373547147819880246876112537808125997465253428138711570309414432726936846596054676118121455274089036423972102433833509598853182547) (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G014082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((63808016770917510834373547147819880246876112537808125997465253428138711570309414432726936846596054676118121455274089036423972102433833509598853182547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288) * (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 : Int) = (323234120307612285805839472310935045128442485350914579704593058432388127592685470166622100773546020193103079701882860884893668340776737010118269959100897289123822959 : Int) * 442952869406735122642224285761261598661946476806861695075810034529714224245625520598294647542321870848158858486048420634760743301906055013795037708288 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogUp - q11EdgeS002G014082P00LogDown) / q11EdgeS002G014082P00LogDown)) + ((q11EdgeS002G014082P00LogK : Rat) * L2.hi)) = N3.frac (323234120307612285805839472310935045128442485350914579704593058432388127592685470166622100773546020193103079701882860884893668340776737010118269959100897289123822959) (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682633047729 : Int) * 211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 ≤ (323234120307444791360922443629969297448989738219311891497187085841907759850488355401909767730480524170999326460964448486653414780786253827060522444001461430384165521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47319351135969023246974998272923541677028313488138086367235268211441202634820295272851193309837956488936406487288830783381579650565866153208888244575137010125111296 rfl
  have hInt114 : (323234120307444791360922443629969297448989738219311891497187085841907759850488355401909767730480524170999326460964448486653414780786253827060522444001461430384165521 : Int) * 1099511627776 < ((1682633047729 : Int)+1) * 211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163897036329858500290767752734758113568727109488766637313170365013863507870486673701402769942383089409576843141754948892464874636918329085760455755424862989874888703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogK : Rat) * L2.lo))) = N3.frac (1682633047729) 1099511627776 := root129_rdn_cert (1682633047729 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682633047731 : Int)-1) * 211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 < (323234120307612285805839472310935045128442485350914579704593058432388127592685470166622100773546020193103079701882860884893668340776737010118269959100897289123822959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20265053444301273979159666001226553974659493133573784110338212980368069729053874862172270301767512471662262057046200779650157035659426249239403786720282470130909183 rfl
  have hInt118 : (323234120307612285805839472310935045128442485350914579704593058432388127592685470166622100773546020193103079701882860884893668340776737010118269959100897289123822959 : Int) * 1099511627776 ≤ (1682633047731 : Int) * 211216387465827523537742751007681655245755422976904723680405633225304710505306968974253963252221045898513249629043779675846454287484195238969344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190951334021526249558583085006455101271095929843330939570067420244936640776253094112081692950453533426850987571997578896196297251824768989729940213279717529869090816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogUp - q11EdgeS002G014082P00LogDown) / q11EdgeS002G014082P00LogDown)) + ((q11EdgeS002G014082P00LogK : Rat) * L2.hi))) = N3.frac (1682633047731) 1099511627776 := root129_rup_cert (1682633047731 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G014082P00LogPositive.lo = N3.frac (1682633047729) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G014082P00LogPositive.hi = N3.frac (1682633047731) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682633047729 : Int) * 1099511627776 = (1682633047729 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogK : Rat) * L2.lo))) = q11EdgeS002G014082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682633047731 : Int) * 1099511627776 = (1682633047731 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P00LogY * q11EdgeS002G014082P00LogP6) / ((1 : Rat) - (q11EdgeS002G014082P00LogY ^ 2))))) + ((q11EdgeS002G014082P00LogUp - q11EdgeS002G014082P00LogDown) / q11EdgeS002G014082P00LogDown)) + ((q11EdgeS002G014082P00LogK : Rat) * L2.hi))) = q11EdgeS002G014082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G014082P00LogValue : QI := ⟨((1682633047729 : Rat) / 1099511627776), ((1682633047731 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P00LogValue_exact : logI q11EdgeS002G014082P00LogArgument = q11EdgeS002G014082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P00LogArgument q11EdgeS002G014082P00LogK q11EdgeS002G014082P00LogPositive q11EdgeS002G014082P00LogValue q11EdgeS002G014082P00LogK_exact q11EdgeS002G014082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00LogArgument = N3.frac (28494949587996522040849154958983014663441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (28494949587996522040849154958983014663441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28494949587996522040849154958983014663440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P00LogPositive.lo = N3.frac (1682633047729) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P00LogPositive.hi = N3.frac (1682633047731) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082P00LogValue.lo = N3.frac (1682633047729) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P00LogValue.hi = N3.frac (1682633047731) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1682633047729 : Int) * 1099511627776 = (1682633047729 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P00LogPositive.lo = q11EdgeS002G014082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1682633047731 : Int) * 1099511627776 = (1682633047731 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082P00LogPositive.hi = q11EdgeS002G014082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P00AtanMagnitude : Rat := ((168303921054920645271 : Rat) / 12989986356250000000)
def q11EdgeS002G014082P00AtanReduced : Rat := ((12989986356250000000 : Rat) / 168303921054920645271)
def q11EdgeS002G014082P00AtanRatio : Rat := ((12989986356250000000 : Rat) / 168303921054920645271)
def q11EdgeS002G014082P00AtanDown : Rat := ((42431100101 : Rat) / 549755813888)
def q11EdgeS002G014082P00AtanUp : Rat := ((84862200203 : Rat) / 1099511627776)
def q11EdgeS002G014082P00AtanIndex : Nat := 0
theorem q11EdgeS002G014082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P00AtanArgument = q11EdgeS002G014082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P00AtanArgument = N3.frac (168303921054920645271) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (168303921054920645271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168303921054920645271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P00AtanMagnitude = N3.frac (168303921054920645271) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168303921054920645271 : Int) * 12989986356250000000 = (168303921054920645271 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082P00AtanArgument = q11EdgeS002G014082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P00AtanMagnitude = q11EdgeS002G014082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P00AtanMagnitude = N3.frac (168303921054920645271) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (168303921054920645271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155313934698670645270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (168303921054920645271 : Int) = (12989986356250000000 : Int) * 1 * (168303921054920645271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P00AtanMagnitude) = N3.frac (12989986356250000000) (168303921054920645271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P00AtanReduced = N3.frac (12989986356250000000) (168303921054920645271) := rfl
  have hInt14 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 168303921054920645271 = (12989986356250000000 : Int) * 168303921054920645271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P00AtanMagnitude) = q11EdgeS002G014082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P00AtanIndex_exact : atIdx q11EdgeS002G014082P00AtanReduced = q11EdgeS002G014082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P00AtanReduced = N3.frac (12989986356250000000) (168303921054920645271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168303921054920645271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168303921054920645270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 168303921054920645271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64384030204920645270 rfl
  have hBridge13 : q11EdgeS002G014082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P00AtanIndex]
theorem q11EdgeS002G014082P00AtanRatio_exact : (q11EdgeS002G014082P00AtanReduced - (q11EdgeS002G014082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P00AtanReduced * ((q11EdgeS002G014082P00AtanIndex : Rat) / 4)) = q11EdgeS002G014082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P00AtanReduced = N3.frac (12989986356250000000) (168303921054920645271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 168303921054920645271) * (168303921054920645271 : Int) = (12989986356250000000 : Int) * 168303921054920645271 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P00AtanReduced - ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (168303921054920645271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168303921054920645271 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P00AtanReduced * ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P00AtanReduced * ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (168303921054920645271 : Int) = (12989986356250000000 : Int) * 168303921054920645271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P00AtanReduced - ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P00AtanReduced * ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (168303921054920645271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P00AtanRatio = N3.frac (12989986356250000000) (168303921054920645271) := rfl
  have hInt35 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168303921054920645271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 168303921054920645271 = (12989986356250000000 : Int) * 168303921054920645271 := rfl
  have hBridge38 : ((q11EdgeS002G014082P00AtanReduced - ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P00AtanReduced * ((q11EdgeS002G014082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P00AtanDown_exact : rdn q11EdgeS002G014082P00AtanRatio = q11EdgeS002G014082P00AtanDown := by
  have hBridge1 : q11EdgeS002G014082P00AtanRatio = N3.frac (12989986356250000000) (168303921054920645271) := rfl
  have hInt2 : 0 < (168303921054920645271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84862200202 : Int) * 168303921054920645271 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4189694989373455258 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((84862200202 : Int)+1) * 168303921054920645271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164114226065547190012 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P00AtanRatio) = N3.frac (84862200202) 1099511627776 := root129_rdn_cert (84862200202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84862200202 : Int) * 549755813888 = (42431100101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P00AtanRatio) = q11EdgeS002G014082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P00AtanUp_exact : rup q11EdgeS002G014082P00AtanRatio = q11EdgeS002G014082P00AtanUp := by
  have hBridge1 : q11EdgeS002G014082P00AtanRatio = N3.frac (12989986356250000000) (168303921054920645271) := rfl
  have hInt2 : 0 < (168303921054920645271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84862200203 : Int)-1) * 168303921054920645271 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4189694989373455257 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (84862200203 : Int) * 168303921054920645271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164114226065547190013 rfl
  have hBridge5 : (rup q11EdgeS002G014082P00AtanRatio) = N3.frac (84862200203) 1099511627776 := root129_rup_cert (84862200203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P00AtanUp = N3.frac (84862200203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84862200203 : Int) * 1099511627776 = (84862200203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P00AtanRatio) = q11EdgeS002G014082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P00AtanH0 : Rat := ((8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G014082P00AtanH1 : Rat := ((9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G014082P00AtanH2 : Rat := ((19050610825719166213414216048364093604365506917585237309054156362150942317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G014082P00AtanH3 : Rat := ((9001347043532059537258984039950883757396671263439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G014082P00AtanH4 : Rat := ((3308342419638200490550175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G014082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P00AtanP1 : Rat := ((1800398255781082210201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G014082P00AtanP2 : Rat := ((3241433879419563122124936617602479148460401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G014082P00AtanP3 : Rat := ((5835871902736688196693521868744283319495973471896721419406750601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G014082P00AtanP4 : Rat := ((10506893594648958878045601259495911811103670754004800776470191643136403908648665080801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G014082P00AtanP5 : Rat := ((18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G014082P00AtanP6 : Rat := ((34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G014082P00AtanH6_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 6 0 = q11EdgeS002G014082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P00AtanH5_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 5 1 = q11EdgeS002G014082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1800398255781082210201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH6)) = q11EdgeS002G014082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P00AtanDown ^ 2) 5 0 q11EdgeS002G014082P00AtanH6 q11EdgeS002G014082P00AtanH5 q11EdgeS002G014082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abc10551af311406 : q11EdgeS002G014082P00AtanH4 = N3.frac (3308342419638200490550175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanH4_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 4 2 = q11EdgeS002G014082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH4 = N3.frac (3308342419638200490550175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_abc10551af311406
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1800398255781082210201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1800398255781082210201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH5) = N3.frac (-1800398255781082210201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1800398255781082210201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308342419638200490550175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH5)) = N3.frac (3308342419638200490550175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308342419638200490550175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308342419638200490550175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH5)) = q11EdgeS002G014082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P00AtanDown ^ 2) 4 1 q11EdgeS002G014082P00AtanH5 q11EdgeS002G014082P00AtanH4 q11EdgeS002G014082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_581b30203e70e70d : q11EdgeS002G014082P00AtanH3 = N3.frac (9001347043532059537258984039950883757396671263439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanH3_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 3 3 = q11EdgeS002G014082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH3 = N3.frac (9001347043532059537258984039950883757396671263439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_581b30203e70e70d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P00AtanH4 = N3.frac (3308342419638200490550175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_abc10551af311406
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1800398255781082210201 : Int) * (3308342419638200490550175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5956333921843181303759408925873918103487335175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH4) = N3.frac (-5956333921843181303759408925873918103487335175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5956333921843181303759408925873918103487335175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001347043532059537258984039950883757396671263439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH4)) = N3.frac (9001347043532059537258984039950883757396671263439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001347043532059537258984039950883757396671263439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001347043532059537258984039950883757396671263439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH4)) = q11EdgeS002G014082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P00AtanDown ^ 2) 3 2 q11EdgeS002G014082P00AtanH4 q11EdgeS002G014082P00AtanH3 q11EdgeS002G014082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_630dc3b0a0392aee : q11EdgeS002G014082P00AtanH2 = N3.frac (19050610825719166213414216048364093604365506917585237309054156362150942317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanH2_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 2 4 = q11EdgeS002G014082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH2 = N3.frac (19050610825719166213414216048364093604365506917585237309054156362150942317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_630dc3b0a0392aee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P00AtanH3 = N3.frac (9001347043532059537258984039950883757396671263439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_581b30203e70e70d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1800398255781082210201 : Int) * (9001347043532059537258984039950883757396671263439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16206009516855321070985440373564189965793430654214844371272157244141239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH3) = N3.frac (-16206009516855321070985440373564189965793430654214844371272157244141239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16206009516855321070985440373564189965793430654214844371272157244141239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19050610825719166213414216048364093604365506917585237309054156362150942317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH3)) = N3.frac (19050610825719166213414216048364093604365506917585237309054156362150942317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19050610825719166213414216048364093604365506917585237309054156362150942317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19050610825719166213414216048364093604365506917585237309054156362150942317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH3)) = q11EdgeS002G014082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P00AtanDown ^ 2) 2 3 q11EdgeS002G014082P00AtanH3 q11EdgeS002G014082P00AtanH2 q11EdgeS002G014082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d05619b6c3c88b97 : q11EdgeS002G014082P00AtanH1 = N3.frac (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanH1_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 1 5 = q11EdgeS002G014082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH1 = N3.frac (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d05619b6c3c88b97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P00AtanH2 = N3.frac (19050610825719166213414216048364093604365506917585237309054156362150942317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_630dc3b0a0392aee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1800398255781082210201 : Int) * (19050610825719166213414216048364093604365506917585237309054156362150942317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-34298686502188989180117736126968169655326269579476748670417230726078810754286760642337219975717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH2) = N3.frac (-34298686502188989180117736126968169655326269579476748670417230726078810754286760642337219975717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-34298686502188989180117736126968169655326269579476748670417230726078810754286760642337219975717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH2)) = N3.frac (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH2)) = q11EdgeS002G014082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P00AtanDown ^ 2) 1 4 q11EdgeS002G014082P00AtanH2 q11EdgeS002G014082P00AtanH1 q11EdgeS002G014082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_19e9f91d162fa812 : q11EdgeS002G014082P00AtanH0 = N3.frac (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanH0_exact : hsum (-q11EdgeS002G014082P00AtanDown ^ 2) 0 6 = q11EdgeS002G014082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge8 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (-1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P00AtanH0 = N3.frac (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19e9f91d162fa812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P00AtanH1 = N3.frac (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d05619b6c3c88b97
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1800398255781082210201 : Int) * (9602674073219104546625546602255190784899844524646827740739086898315576592670087595906573758195163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17288637652257895947357017723337794550244970701239951693444656892700531940569003807355793252714344605996869852747457763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH1) = N3.frac (-17288637652257895947357017723337794550244970701239951693444656892700531940569003807355793252714344605996869852747457763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17288637652257895947357017723337794550244970701239951693444656892700531940569003807355793252714344605996869852747457763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH1)) = N3.frac (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P00AtanDown ^ 2)) * q11EdgeS002G014082P00AtanH1)) = q11EdgeS002G014082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P00AtanDown ^ 2) 0 5 q11EdgeS002G014082P00AtanH1 q11EdgeS002G014082P00AtanH0 q11EdgeS002G014082P00AtanH1_exact hBridge33
theorem q11EdgeS002G014082P00AtanP0_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4980e23a6e44e8ec : q11EdgeS002G014082P00AtanP1 = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanP1_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP1 = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4980e23a6e44e8ec
  have hBridge2 : q11EdgeS002G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge10 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1800398255781082210201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00AtanP0 * (q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1800398255781082210201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1800398255781082210201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P00AtanP0 * (q11EdgeS002G014082P00AtanDown ^ 2)) = q11EdgeS002G014082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00AtanDown ^ 2) 0 q11EdgeS002G014082P00AtanP0 q11EdgeS002G014082P00AtanP1 q11EdgeS002G014082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_715549accf0b6add : q11EdgeS002G014082P00AtanP2 = N3.frac (3241433879419563122124936617602479148460401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanP2_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP2 = N3.frac (3241433879419563122124936617602479148460401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_715549accf0b6add
  have hBridge2 : q11EdgeS002G014082P00AtanP1 = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4980e23a6e44e8ec
  have hBridge3 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge10 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1800398255781082210201 : Int) * (1800398255781082210201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3241433879419563122124936617602479148460401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00AtanP1 * (q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (3241433879419563122124936617602479148460401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3241433879419563122124936617602479148460401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3241433879419563122124936617602479148460401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P00AtanP1 * (q11EdgeS002G014082P00AtanDown ^ 2)) = q11EdgeS002G014082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00AtanDown ^ 2) 1 q11EdgeS002G014082P00AtanP1 q11EdgeS002G014082P00AtanP2 q11EdgeS002G014082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6faab9d95c23025f : q11EdgeS002G014082P00AtanP3 = N3.frac (5835871902736688196693521868744283319495973471896721419406750601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanP3_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP3 = N3.frac (5835871902736688196693521868744283319495973471896721419406750601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6faab9d95c23025f
  have hBridge2 : q11EdgeS002G014082P00AtanP2 = N3.frac (3241433879419563122124936617602479148460401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_715549accf0b6add
  have hBridge3 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge10 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3241433879419563122124936617602479148460401 : Int) * (1800398255781082210201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5835871902736688196693521868744283319495973471896721419406750601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00AtanP2 * (q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (5835871902736688196693521868744283319495973471896721419406750601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5835871902736688196693521868744283319495973471896721419406750601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5835871902736688196693521868744283319495973471896721419406750601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P00AtanP2 * (q11EdgeS002G014082P00AtanDown ^ 2)) = q11EdgeS002G014082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00AtanDown ^ 2) 2 q11EdgeS002G014082P00AtanP2 q11EdgeS002G014082P00AtanP3 q11EdgeS002G014082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d9c82803ff75af3e : q11EdgeS002G014082P00AtanP4 = N3.frac (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanP4_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP4 = N3.frac (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9c82803ff75af3e
  have hBridge2 : q11EdgeS002G014082P00AtanP3 = N3.frac (5835871902736688196693521868744283319495973471896721419406750601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6faab9d95c23025f
  have hBridge3 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge10 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5835871902736688196693521868744283319495973471896721419406750601 : Int) * (1800398255781082210201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00AtanP3 * (q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P00AtanP3 * (q11EdgeS002G014082P00AtanDown ^ 2)) = q11EdgeS002G014082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00AtanDown ^ 2) 3 q11EdgeS002G014082P00AtanP3 q11EdgeS002G014082P00AtanP4 q11EdgeS002G014082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b29ca92c2d8d40f9 : q11EdgeS002G014082P00AtanP5 = N3.frac (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanP5_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP5 = N3.frac (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b29ca92c2d8d40f9
  have hBridge2 : q11EdgeS002G014082P00AtanP4 = N3.frac (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9c82803ff75af3e
  have hBridge3 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge10 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10506893594648958878045601259495911811103670754004800776470191643136403908648665080801 : Int) * (1800398255781082210201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00AtanP4 * (q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P00AtanP4 * (q11EdgeS002G014082P00AtanDown ^ 2)) = q11EdgeS002G014082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00AtanDown ^ 2) 4 q11EdgeS002G014082P00AtanP4 q11EdgeS002G014082P00AtanP5 q11EdgeS002G014082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c716423a86a54379 : q11EdgeS002G014082P00AtanP6 = N3.frac (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanP6_exact : (q11EdgeS002G014082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P00AtanP6 = N3.frac (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c716423a86a54379
  have hBridge2 : q11EdgeS002G014082P00AtanP5 = N3.frac (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b29ca92c2d8d40f9
  have hBridge3 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42431100101 : Int) * (42431100101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1800398255781082210201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P00AtanDown ^ 2) = (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanDown) := pow_two q11EdgeS002G014082P00AtanDown
  have hBridge10 : (q11EdgeS002G014082P00AtanDown ^ 2) = N3.frac (1800398255781082210201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18916592901483410572855196905209661251377954586145413545261852056468382567921258236243909022755255331451001 : Int) * (1800398255781082210201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P00AtanP5 * (q11EdgeS002G014082P00AtanDown ^ 2)) = N3.frac (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P00AtanP5 * (q11EdgeS002G014082P00AtanDown ^ 2)) = q11EdgeS002G014082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P00AtanDown ^ 2) 5 q11EdgeS002G014082P00AtanP5 q11EdgeS002G014082P00AtanP6 q11EdgeS002G014082P00AtanP5_exact hBridge19
def q11EdgeS002G014082P00AtanSeries : QI := ⟨((111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Rat) / (3465 * 2 ^ 507)), ((111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS002G014082P00AtanShifted : QI := ⟨((111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Rat) / (3465 * 2 ^ 507)), ((111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS002G014082P00AtanPositive : QI := ⟨((41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267 : Rat) / (66089630126953125 * 2 ^ 507)), ((41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS002G014082P00AtanValue : QI := ⟨((410603633699 : Rat) / 274877906944), ((821207267399 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dc6001c14312fe76 : q11EdgeS002G014082P00AtanSeries.lo = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_613f4d4b011b640c : q11EdgeS002G014082P00AtanSeries.hi = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanSeries_exact : atser q11EdgeS002G014082P00AtanRatio = q11EdgeS002G014082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P00AtanRatio q11EdgeS002G014082P00AtanDown q11EdgeS002G014082P00AtanUp q11EdgeS002G014082P00AtanH0 q11EdgeS002G014082P00AtanP6 q11EdgeS002G014082P00AtanSeries
    q11EdgeS002G014082P00AtanDown_exact q11EdgeS002G014082P00AtanUp_exact q11EdgeS002G014082P00AtanH0_exact q11EdgeS002G014082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00AtanDown = N3.frac (42431100101) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G014082P00AtanUp = N3.frac (84862200203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P00AtanH0 = N3.frac (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19e9f91d162fa812
  have hBridge7 : q11EdgeS002G014082P00AtanP6 = N3.frac (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c716423a86a54379
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42431100101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42431100101 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42431100101 : Int) * (8720500256460181814167642914884510002864238009917177501390768888432830728106652421379871891430564547899280953277692058397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (370020419312658146477607036516688066785868279711884789280896781422449941639082083095583376771846488422856199394448455780095844598097 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanH0) = N3.frac (370020419312658146477607036516688066785868279711884789280896781422449941639082083095583376771846488422856199394448455780095844598097) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42431100101 : Int) * (34057400865151533499780256657602143259972203083890249948095865825646127993514853620565467944245584454841469655381091689413861201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1445092985289128720462830931742188223296023015530048096045565737192255869895887032804575642566191080930627913033429074776178746636551081301 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) = N3.frac (1445092985289128720462830931742188223296023015530048096045565737192255869895887032804575642566191080930627913033429074776178746636551081301) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1445092985289128720462830931742188223296023015530048096045565737192255869895887032804575642566191080930627913033429074776178746636551081301 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (111160998868394516958679302441706786407386385810003699695812749014788913068914387138813510966630083148509839464109928828936826664350083177 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) / (13 : Rat)) = N3.frac (111160998868394516958679302441706786407386385810003699695812749014788913068914387138813510966630083148509839464109928828936826664350083177) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((370020419312658146477607036516688066785868279711884789280896781422449941639082083095583376771846488422856199394448455780095844598097 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (111160998868394516958679302441706786407386385810003699695812749014788913068914387138813510966630083148509839464109928828936826664350083177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanH0) - ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) / (13 : Rat))) = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((370020419312658146477607036516688066785868279711884789280896781422449941639082083095583376771846488422856199394448455780095844598097 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (111160998868394516958679302441706786407386385810003699695812749014788913068914387138813510966630083148509839464109928828936826664350083177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (111831809672926388108869907917885844299893700014083694293262978374894665086849093223161640259563509784913731743622369041675169854533644486496563032234145073 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanH0) + ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) / (13 : Rat))) = N3.frac (111831809672926388108869907917885844299893700014083694293262978374894665086849093223161640259563509784913731743622369041675169854533644486496563032234145073) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84862200203 : Int) * 549755813888 - (42431100101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G014082P00AtanUp - q11EdgeS002G014082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((111831809672926388108869907917885844299893700014083694293262978374894665086849093223161640259563509784913731743622369041675169854533644486496563032234145073 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanH0) + ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P00AtanUp - q11EdgeS002G014082P00AtanDown)) = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P00AtanSeries.lo = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc6001c14312fe76
  have hBridge52 : q11EdgeS002G014082P00AtanSeries.hi = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_613f4d4b011b640c
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanH0) - ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) / (13 : Rat))) = q11EdgeS002G014082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanH0) + ((q11EdgeS002G014082P00AtanDown * q11EdgeS002G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P00AtanUp - q11EdgeS002G014082P00AtanDown)) = q11EdgeS002G014082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_47442c3bc09f13b3 : q11EdgeS002G014082P00AtanShifted.lo = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b476c9984de67f41 : q11EdgeS002G014082P00AtanShifted.hi = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanShifted_exact : atanS q11EdgeS002G014082P00AtanReduced = q11EdgeS002G014082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P00AtanReduced q11EdgeS002G014082P00AtanRatio q11EdgeS002G014082P00AtanIndex q11EdgeS002G014082P00AtanSeries q11EdgeS002G014082P00AtanShifted
    q11EdgeS002G014082P00AtanIndex_exact q11EdgeS002G014082P00AtanRatio_exact q11EdgeS002G014082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00AtanSeries.lo = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc6001c14312fe76
  have hBridge5 : q11EdgeS002G014082P00AtanSeries.hi = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_613f4d4b011b640c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P00AtanSeries.lo) = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P00AtanSeries.hi) = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P00AtanShifted.lo = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47442c3bc09f13b3
  have hBridge17 : q11EdgeS002G014082P00AtanShifted.hi = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b476c9984de67f41
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P00AtanSeries.lo) = q11EdgeS002G014082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P00AtanSeries.hi) = q11EdgeS002G014082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_64e8723a6eca42fc : q11EdgeS002G014082P00AtanPositive.lo = N3.frac (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac733d8fe0216b4b : q11EdgeS002G014082P00AtanPositive.hi = N3.frac (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P00AtanPositive_exact : atanP q11EdgeS002G014082P00AtanMagnitude = q11EdgeS002G014082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P00AtanMagnitude q11EdgeS002G014082P00AtanReduced q11EdgeS002G014082P00AtanShifted q11EdgeS002G014082P00AtanPositive
    q11EdgeS002G014082P00AtanReduced_exact q11EdgeS002G014082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00AtanMagnitude = N3.frac (168303921054920645271) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (168303921054920645271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155313934698670645270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P00AtanShifted.lo = N3.frac (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47442c3bc09f13b3
  have hBridge24 : q11EdgeS002G014082P00AtanShifted.hi = N3.frac (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b476c9984de67f41
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (111831809674246805433924218596808846546138001924413148951995171372664071686592979096576006455085587500626011978005767517790364428304729354139230745684620593 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P00AtanShifted.hi) = N3.frac (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (111831809672925617763147749943883320652327778986053891105609315049255773104498420735994072682860637807282732997146149868487683572726859954287779086157728463 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P00AtanShifted.lo) = N3.frac (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P00AtanPositive.lo = N3.frac (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64e8723a6eca42fc
  have hBridge46 : q11EdgeS002G014082P00AtanPositive.hi = N3.frac (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac733d8fe0216b4b
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P00AtanShifted.hi) = q11EdgeS002G014082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P00AtanShifted.lo) = q11EdgeS002G014082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P00AtanValue_exact : atanI q11EdgeS002G014082P00AtanArgument = q11EdgeS002G014082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P00AtanArgument q11EdgeS002G014082P00AtanMagnitude q11EdgeS002G014082P00AtanPositive q11EdgeS002G014082P00AtanValue
    q11EdgeS002G014082P00AtanMagnitude_exact q11EdgeS002G014082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00AtanArgument = N3.frac (168303921054920645271) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (168303921054920645271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168303921054920645271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P00AtanPositive.lo = N3.frac (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64e8723a6eca42fc
  have hBridge10 : q11EdgeS002G014082P00AtanPositive.hi = N3.frac (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac733d8fe0216b4b
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1642414534796 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17294310241569993190025359993360119547308176412955449781948109475372795643364064831908178817522424240834849807355430036582801066687942999923313097952577364784712559624192 rfl
  have hInt13 : (41364147313432293818142795565545294864023472678574041304544924443019451765545638725696750830341842610865091443521319144489315705256088844471392746615376194872725115933267 : Int) * 1099511627776 < ((1642414534796 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10396848099152984299221960073797182851204188551739910314632956419288101828662784124806984439091974940141279002463895271148980656777615806057603279237822635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P00AtanPositive.lo) = N3.frac (1642414534796) 1099511627776 := root129_rdn_cert (1642414534796 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1642414534798 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17310465714522896496035165758200415825484730545065000504828586219811192392347057253110413165720349663844225933416785346636898527426316906625521856087419016168480067026943 rfl
  have hInt17 : (41364147313457493473256693645703452405389124236687981385690048529870827327436292436986574745425383641486666202768174741188085983543960140654435117366624508349956357975469 : Int) * 1099511627776 ≤ (1642414534798 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10380692626200080993212154308956886573027634419630359591752479674849705079679791703604750090894049517131902876402539961094883196039241899355394521102980983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS002G014082P00AtanPositive.hi) = N3.frac (1642414534798) 1099511627776 := root129_rup_cert (1642414534798 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P00AtanValue.lo = N3.frac (410603633699) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G014082P00AtanValue.hi = N3.frac (821207267399) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642414534796 : Int) * 274877906944 = (410603633699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P00AtanPositive.lo) = q11EdgeS002G014082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642414534798 : Int) * 549755813888 = (821207267399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P00AtanPositive.hi) = q11EdgeS002G014082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P00 : EV := ⟨⟨((-8801720689 : Rat) / 34359738368), ((-70413765511 : Rat) / 274877906944)⟩, ⟨((1682633047729 : Rat) / 2199023255552), ((1682633047731 : Rat) / 2199023255552)⟩, ⟨((410603633699 : Rat) / 274877906944), ((821207267399 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G014082P00AtU_exact : edge q11EdgeS002G014082P00U q11EdgeS002G014082Y = q11EdgeS002G014082P00 := by
  refine q11Edge082_exact q11EdgeS002G014082P00U q11EdgeS002G014082Y q11EdgeS002G014082P00LogArgument q11EdgeS002G014082P00AtanArgument q11EdgeS002G014082P00LogValue q11EdgeS002G014082P00AtanValue q11EdgeS002G014082P00
    q11EdgeS002G014082P00LogArgument_exact q11EdgeS002G014082P00AtanArgument_exact q11EdgeS002G014082P00LogValue_exact q11EdgeS002G014082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P00U = N3.frac (168303921054920645271) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (168303921054920645271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168303921054920645271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P00LogValue.lo = N3.frac (1682633047729) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P00LogValue.hi = N3.frac (1682633047731) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1682633047729 : Int) * (2199023255552 : Int) = (1682633047729 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) = N3.frac (1682633047729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1682633047731 : Int) * (2199023255552 : Int) = (1682633047731 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) = N3.frac (1682633047731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P00AtanValue.lo = N3.frac (410603633699) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G014082P00AtanValue.hi = N3.frac (821207267399) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1682633047729 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516390207823 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) - (1 : Rat)) = N3.frac (-516390207823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168303921054920645271 : Int) * (-516390207823 : Int) * (172704395696615703266239447040000 : Int) = (-86910496770976257408264952155033 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) - (1 : Rat))) = N3.frac (-86910496770976257408264952155033) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (410603633699 : Int) * (269850618275962036353499136 : Int) = (66671694994708533990859375 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.lo) = N3.frac (66671694994708533990859375) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86910496770976257408264952155033 : Int) * 269850618275962036353499136 + (66671694994708533990859375 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (-44240611974362795654114952155033 : Int) * 172704395696615703266239447040000 * 269850618275962036353499136 := rfl
  have hBridge57 : ((q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.lo)) = N3.frac (-44240611974362795654114952155033) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1682633047731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516390207821 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) - (1 : Rat)) = N3.frac (-516390207821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168303921054920645271 : Int) * (-516390207821 : Int) * (172704395696615703266239447040000 : Int) = (-86910496770639649566155110864491 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) - (1 : Rat))) = N3.frac (-86910496770639649566155110864491) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (821207267399 : Int) * (539701236551924072706998272 : Int) = (133343389989579442811171875 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.hi) = N3.frac (133343389989579442811171875) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-86910496770639649566155110864491 : Int) * 539701236551924072706998272 + (133343389989579442811171875 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (-44240611973974227866580110864491 : Int) * 172704395696615703266239447040000 * 539701236551924072706998272 := rfl
  have hBridge77 : ((q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.hi)) = N3.frac (-44240611973974227866580110864491) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-281655062048 : Int) * 172704395696615703266239447040000 ≤ (-44240611974362795654114952155033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154605457033838003075716996923392 rfl
  have hInt80 : (-44240611974362795654114952155033 : Int) * 1099511627776 < ((-281655062048 : Int)+1) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18098938662777700190522450116607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.lo))) = N3.frac (-281655062048) 1099511627776 := root129_rdn_cert (-281655062048 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-281655062044 : Int)-1) * 172704395696615703266239447040000 < (-44240611973974227866580110864491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63727070517743162954649629097983 rfl
  have hInt84 : (-44240611973974227866580110864491 : Int) * 1099511627776 ≤ (-281655062044 : Int) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108977325178872540311589817942016 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.hi))) = N3.frac (-281655062044) 1099511627776 := root129_rup_cert (-281655062044 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P00.g.lo = N3.frac (-8801720689) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-281655062048 : Int) * 34359738368 = (-8801720689 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.lo))) = q11EdgeS002G014082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P00.g.hi = N3.frac (-70413765511) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-281655062044 : Int) * 274877906944 = (-70413765511 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P00AtanValue.hi))) = q11EdgeS002G014082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P00.l.lo = N3.frac (1682633047729) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1682633047729 : Int) * 2199023255552 = (1682633047729 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.lo) = q11EdgeS002G014082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P00.l.hi = N3.frac (1682633047731) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1682633047731 : Int) * 2199023255552 = (1682633047731 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P00LogValue.hi) = q11EdgeS002G014082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P00.a.lo = N3.frac (410603633699) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (410603633699 : Int) * 274877906944 = (410603633699 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G014082P00AtanValue.lo = q11EdgeS002G014082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P00.a.hi = N3.frac (821207267399) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821207267399 : Int) * 549755813888 = (821207267399 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G014082P00AtanValue.hi = q11EdgeS002G014082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P00_exact : edge (q11EdgeS002G014082X - pinnedEdge 0) q11EdgeS002G014082Y = q11EdgeS002G014082P00 := by
  rw [q11EdgeS002G014082P00U_exact]
  exact q11EdgeS002G014082P00AtU_exact

end Li2Lean.P0.Q11Data
end
