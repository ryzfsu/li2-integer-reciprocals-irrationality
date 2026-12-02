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
def q11EdgeS002G014082E2U : Rat := ((30864404803324266521 : Rat) / 78536866429483645000)
def q11EdgeS002G014082E2LogArgument : Rat := ((1121351229399027207059576649502641443441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082E2AtanArgument : Rat := ((30864404803324266521 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082E2U_exact : q11EdgeS002G014082X - 2 = q11EdgeS002G014082E2U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 1 - (2 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (30864404803324266521 : Int) * 78536866429483645000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082X - (2 : Rat)) = N3.frac (30864404803324266521) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082E2U = N3.frac (30864404803324266521) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30864404803324266521 : Int) * 78536866429483645000 = (30864404803324266521 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X - (2 : Rat)) = q11EdgeS002G014082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082E2LogArgument_exact : q11EdgeS002G014082E2U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082E2LogArgument := by
  have hBridge1 : q11EdgeS002G014082E2U = N3.frac (30864404803324266521) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30864404803324266521 : Int) * (30864404803324266521 : Int) * (6168039388562555137569341322486025000000 : Int) = (952611483863466055145514149502641443441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082E2U * q11EdgeS002G014082E2U) = N3.frac (952611483863466055145514149502641443441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2U ^ 2) = (q11EdgeS002G014082E2U * q11EdgeS002G014082E2U) := pow_two q11EdgeS002G014082E2U
  have hBridge8 : (q11EdgeS002G014082E2U ^ 2) = N3.frac (952611483863466055145514149502641443441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((952611483863466055145514149502641443441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (1121351229399027207059576649502641443441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082E2U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (1121351229399027207059576649502641443441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082E2LogArgument = N3.frac (1121351229399027207059576649502641443441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121351229399027207059576649502641443441 : Int) * 6168039388562555137569341322486025000000 = (1121351229399027207059576649502641443441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082E2U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082E2AtanArgument_exact : q11EdgeS002G014082E2U / q11EdgeS002G014082Y = q11EdgeS002G014082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G014082E2U = N3.frac (30864404803324266521) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30864404803324266521 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (30864404803324266521 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082E2U / q11EdgeS002G014082Y) = N3.frac (30864404803324266521) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082E2AtanArgument = N3.frac (30864404803324266521) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30864404803324266521 : Int) * 12989986356250000000 = (30864404803324266521 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082E2U / q11EdgeS002G014082Y) = q11EdgeS002G014082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082E2LogK : Int := -2
def q11EdgeS002G014082E2LogDown : Rat := ((99945755683 : Rat) / 137438953472)
def q11EdgeS002G014082E2LogUp : Rat := ((799566045465 : Rat) / 1099511627776)
def q11EdgeS002G014082E2LogY : Rat := ((-37493197789 : Rat) / 237384709155)
theorem q11EdgeS002G014082E2LogK_exact : logRed q11EdgeS002G014082E2LogArgument = q11EdgeS002G014082E2LogK := by
  have hBridge1 : q11EdgeS002G014082E2LogArgument = N3.frac (1121351229399027207059576649502641443441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-262310439506513796093837824987134433839 : Int) * 1121351229399027207059576649502641443441 + (47688108861668185276678912295986451331 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082E2LogArgument.num = (1121351229399027207059576649502641443441 : Int) ∧ q11EdgeS002G014082E2LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (-262310439506513796093837824987134433839) (47688108861668185276678912295986451331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1121351229399027207059576649502641443441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1121351229399027207059576649502641443441 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1121351229399027207059576649502641443441 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (771004923570319392196167665310753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1121351229399027207059576649502641443441 : Int) * 8 * (771004923570319392196167665310753125000 : Int) = (1121351229399027207059576649502641443441 : Int) * 6168039388562555137569341322486025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G014082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1121351229399027207059576649502641443441) (771004923570319392196167665310753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (771004923570319392196167665310753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771004923570319392196167665310753124999 rfl
  have hInt42 : (4 : Int) * 771004923570319392196167665310753125000 < (1121351229399027207059576649502641443441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280033993915804052394059287264911830322 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G014082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1121351229399027207059576649502641443441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G014082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G014082E2LogDown_exact : rdn (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK) = q11EdgeS002G014082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G014082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G014082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G014082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G014082E2LogArgument = N3.frac (1121351229399027207059576649502641443441) (6168039388562555137569341322486025000000) := rfl
  have hInt11 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1121351229399027207059576649502641443441 : Int) * 4 * (1542009847140638784392335330621506250000 : Int) = (1121351229399027207059576649502641443441 : Int) * 6168039388562555137569341322486025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK) = N3.frac (1121351229399027207059576649502641443441) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1542009847140638784392335330621506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (799566045464 : Int) * 1542009847140638784392335330621506250000 ≤ (1121351229399027207059576649502641443441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355509981542435927240776625831998617216 rfl
  have hInt19 : (1121351229399027207059576649502641443441 : Int) * 1099511627776 < ((799566045464 : Int)+1) * 1542009847140638784392335330621506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186499865598202857151558704789507632783 rfl
  have hBridge20 : (rdn (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK)) = N3.frac (799566045464) 1099511627776 := root129_rdn_cert (799566045464 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G014082E2LogDown = N3.frac (99945755683) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (799566045464 : Int) * 137438953472 = (99945755683 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK)) = q11EdgeS002G014082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G014082E2LogUp_exact : rup (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK) = q11EdgeS002G014082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G014082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G014082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G014082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G014082E2LogArgument = N3.frac (1121351229399027207059576649502641443441) (6168039388562555137569341322486025000000) := rfl
  have hInt18 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1121351229399027207059576649502641443441 : Int) * 4 * (1542009847140638784392335330621506250000 : Int) = (1121351229399027207059576649502641443441 : Int) * 6168039388562555137569341322486025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK) = N3.frac (1121351229399027207059576649502641443441) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1542009847140638784392335330621506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((799566045465 : Int)-1) * 1542009847140638784392335330621506250000 < (1121351229399027207059576649502641443441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355509981542435927240776625831998617215 rfl
  have hInt26 : (1121351229399027207059576649502641443441 : Int) * 1099511627776 ≤ (799566045465 : Int) * 1542009847140638784392335330621506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1186499865598202857151558704789507632784 rfl
  have hBridge27 : (rup (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK)) = N3.frac (799566045465) 1099511627776 := root129_rup_cert (799566045465 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G014082E2LogUp = N3.frac (799566045465) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (799566045465 : Int) * 1099511627776 = (799566045465 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G014082E2LogArgument / pow2z q11EdgeS002G014082E2LogK)) = q11EdgeS002G014082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G014082E2LogY_exact : logCoordinate q11EdgeS002G014082E2LogDown = q11EdgeS002G014082E2LogY := by
  have hBridge1 : q11EdgeS002G014082E2LogDown = N3.frac (99945755683) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((99945755683 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-37493197789 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082E2LogDown - (1 : Rat)) = N3.frac (-37493197789) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((99945755683 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (237384709155 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082E2LogDown + (1 : Rat)) = N3.frac (237384709155) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37493197789 : Int) * 137438953472 * (237384709155 : Int) = (-37493197789 : Int) * 137438953472 * (237384709155 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082E2LogDown - (1 : Rat)) / (q11EdgeS002G014082E2LogDown + (1 : Rat))) = N3.frac (-37493197789) (237384709155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082E2LogDown = ((q11EdgeS002G014082E2LogDown - (1 : Rat)) / (q11EdgeS002G014082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082E2LogDown = N3.frac (-37493197789) (237384709155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt23 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37493197789 : Int) * 237384709155 = (-37493197789 : Int) * 237384709155 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082E2LogDown = q11EdgeS002G014082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082E2LogH0 : Rat := ((44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532 : Rat) / 43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125)
def q11EdgeS002G014082E2LogH1 : Rat := ((262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567 : Rat) / 776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125)
def q11EdgeS002G014082E2LogH2 : Rat := ((2805808416717118643925876900114199561777376796921127572977746347677152 : Rat) / 13778665943047833300249983929592204932714960649071742309850534922453125)
def q11EdgeS002G014082E2LogH3 : Rat := ((35621973029389727813452673896122744057761261287 : Rat) / 244512850743429419022604636552406078832025948125)
def q11EdgeS002G014082E2LogH4 : Rat := ((70279795607849891038996 : Rat) / 619866501546643348954275)
def q11EdgeS002G014082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082E2LogP1 : Rat := ((1405739880445074488521 : Rat) / 56351500140603940814025)
def q11EdgeS002G014082E2LogP2 : Rat := ((1976104611473732316367235135292229760767441 : Rat) / 3175491568096485961332527747433845179636700625)
def q11EdgeS002G014082E2LogP3 : Rat := ((2777889060280044838777859993751498563476780615886262995505044761 : Rat) / 178943713546075757146103687397301362762531956481451198829227726265625)
def q11EdgeS002G014082E2LogP4 : Rat := ((3904989435487750550730430547915034283899918444878975821025008031557265799077285688481 : Rat) / 10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625)
def q11EdgeS002G014082E2LogP5 : Rat := ((5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601 : Rat) / 568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625)
def q11EdgeS002G014082E2LogP6 : Rat := ((7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121 : Rat) / 32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625)
theorem q11EdgeS002G014082E2LogH6_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 6 0 = q11EdgeS002G014082E2LogH6 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082E2LogH5_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 5 1 = q11EdgeS002G014082E2LogH5 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1405739880445074488521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56351500140603940814025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH6)) = q11EdgeS002G014082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 5 0 q11EdgeS002G014082E2LogH6 q11EdgeS002G014082E2LogH5 q11EdgeS002G014082E2LogH6_exact hBridge32
theorem q11EdgeS002G014082E2LogH4_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 4 2 = q11EdgeS002G014082E2LogH4 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH4 = N3.frac (70279795607849891038996) (619866501546643348954275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619866501546643348954275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1405739880445074488521 : Int) * (1 : Int) * (619866501546643348954275 : Int) = (1405739880445074488521 : Int) * 56351500140603940814025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH5) = N3.frac (1405739880445074488521) (619866501546643348954275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619866501546643348954275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (619866501546643348954275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 619866501546643348954275 + (1405739880445074488521 : Int) * 9) * (619866501546643348954275 : Int) = (70279795607849891038996 : Int) * 9 * 619866501546643348954275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH5)) = N3.frac (70279795607849891038996) (619866501546643348954275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (619866501546643348954275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (619866501546643348954275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70279795607849891038996 : Int) * 619866501546643348954275 = (70279795607849891038996 : Int) * 619866501546643348954275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH5)) = q11EdgeS002G014082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 4 1 q11EdgeS002G014082E2LogH5 q11EdgeS002G014082E2LogH4 q11EdgeS002G014082E2LogH5_exact hBridge32
theorem q11EdgeS002G014082E2LogH3_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 3 3 = q11EdgeS002G014082E2LogH3 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH3 = N3.frac (35621973029389727813452673896122744057761261287) (244512850743429419022604636552406078832025948125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E2LogH4 = N3.frac (70279795607849891038996) (619866501546643348954275) := rfl
  have hInt19 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (619866501546643348954275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34930407249061345574657805221772296976003706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1405739880445074488521 : Int) * (70279795607849891038996 : Int) * (34930407249061345574657805221772296976003706875 : Int) = (98795111475483176970695524907206725965364916 : Int) * 56351500140603940814025 * 619866501546643348954275 := rfl
  have hBridge23 : ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH4) = N3.frac (98795111475483176970695524907206725965364916) (34930407249061345574657805221772296976003706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34930407249061345574657805221772296976003706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (244512850743429419022604636552406078832025948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34930407249061345574657805221772296976003706875 + (98795111475483176970695524907206725965364916 : Int) * 7) * (244512850743429419022604636552406078832025948125 : Int) = (35621973029389727813452673896122744057761261287 : Int) * 7 * 34930407249061345574657805221772296976003706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH4)) = N3.frac (35621973029389727813452673896122744057761261287) (244512850743429419022604636552406078832025948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (244512850743429419022604636552406078832025948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (244512850743429419022604636552406078832025948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35621973029389727813452673896122744057761261287 : Int) * 244512850743429419022604636552406078832025948125 = (35621973029389727813452673896122744057761261287 : Int) * 244512850743429419022604636552406078832025948125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH4)) = q11EdgeS002G014082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 3 2 q11EdgeS002G014082E2LogH4 q11EdgeS002G014082E2LogH3 q11EdgeS002G014082E2LogH4_exact hBridge32
theorem q11EdgeS002G014082E2LogH2_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 2 4 = q11EdgeS002G014082E2LogH2 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH2 = N3.frac (2805808416717118643925876900114199561777376796921127572977746347677152) (13778665943047833300249983929592204932714960649071742309850534922453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E2LogH3 = N3.frac (35621973029389727813452673896122744057761261287) (244512850743429419022604636552406078832025948125) := rfl
  have hInt19 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244512850743429419022604636552406078832025948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1405739880445074488521 : Int) * (35621973029389727813452673896122744057761261287 : Int) * (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) = (50075228107551983875880114195758575234384667106779111007639363186527 : Int) * 56351500140603940814025 * 244512850743429419022604636552406078832025948125 := rfl
  have hBridge23 : ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH3) = N3.frac (50075228107551983875880114195758575234384667106779111007639363186527) (13778665943047833300249983929592204932714960649071742309850534922453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13778665943047833300249983929592204932714960649071742309850534922453125 + (50075228107551983875880114195758575234384667106779111007639363186527 : Int) * 5) * (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) = (2805808416717118643925876900114199561777376796921127572977746347677152 : Int) * 5 * 13778665943047833300249983929592204932714960649071742309850534922453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH3)) = N3.frac (2805808416717118643925876900114199561777376796921127572977746347677152) (13778665943047833300249983929592204932714960649071742309850534922453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2805808416717118643925876900114199561777376796921127572977746347677152 : Int) * 13778665943047833300249983929592204932714960649071742309850534922453125 = (2805808416717118643925876900114199561777376796921127572977746347677152 : Int) * 13778665943047833300249983929592204932714960649071742309850534922453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH3)) = q11EdgeS002G014082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 2 3 q11EdgeS002G014082E2LogH3 q11EdgeS002G014082E2LogH2 q11EdgeS002G014082E2LogH3_exact hBridge32
theorem q11EdgeS002G014082E2LogH1_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 1 5 = q11EdgeS002G014082E2LogH1 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH1 = N3.frac (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567) (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E2LogH2 = N3.frac (2805808416717118643925876900114199561777376796921127572977746347677152) (13778665943047833300249983929592204932714960649071742309850534922453125) := rfl
  have hInt19 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13778665943047833300249983929592204932714960649071742309850534922453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1405739880445074488521 : Int) * (2805808416717118643925876900114199561777376796921127572977746347677152 : Int) * (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) = (3944236788267706102416413328851489663023718621666078563461192535575778487829444262837972192 : Int) * 56351500140603940814025 * 13778665943047833300249983929592204932714960649071742309850534922453125 := rfl
  have hBridge23 : ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH2) = N3.frac (3944236788267706102416413328851489663023718621666078563461192535575778487829444262837972192) (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 + (3944236788267706102416413328851489663023718621666078563461192535575778487829444262837972192 : Int) * 3) * (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) = (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567 : Int) * 3 * 776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH2)) = N3.frac (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567) (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567 : Int) * 776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 = (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567 : Int) * 776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH2)) = q11EdgeS002G014082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 1 4 q11EdgeS002G014082E2LogH2 q11EdgeS002G014082E2LogH1 q11EdgeS002G014082E2LogH2_exact hBridge32
theorem q11EdgeS002G014082E2LogH0_exact : hsum (q11EdgeS002G014082E2LogY ^ 2) 0 6 = q11EdgeS002G014082E2LogH0 := by
  have hBridge1 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt2 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge6 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge8 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082E2LogH0 = N3.frac (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532) (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082E2LogH1 = N3.frac (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567) (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125) := rfl
  have hInt19 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1405739880445074488521 : Int) * (262760402063932609092935241387610944309432678664872502340555383359885221293857954450306331567 : Int) * (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) = (369372776183052329786566813809842428655395187919098996667963121886579110399375314962649815416032198193950361442407 : Int) * 56351500140603940814025 * 776448495826994708971556484176278363939226880129619271331282572472928328418085530562405078125 := rfl
  have hBridge23 : ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH1) = N3.frac (369372776183052329786566813809842428655395187919098996667963121886579110399375314962649815416032198193950361442407) (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 + (369372776183052329786566813809842428655395187919098996667963121886579110399375314962649815416032198193950361442407 : Int) * 1) * (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) = (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532 : Int) * 1 * 43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH1)) = N3.frac (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532) (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532 : Int) * 43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 = (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532 : Int) * 43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082E2LogY ^ 2) * q11EdgeS002G014082E2LogH1)) = q11EdgeS002G014082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 0 5 q11EdgeS002G014082E2LogH1 q11EdgeS002G014082E2LogH0 q11EdgeS002G014082E2LogH1_exact hBridge32
theorem q11EdgeS002G014082E2LogP0_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082E2LogP0 := by
  have hBridge1 : q11EdgeS002G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082E2LogP1_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082E2LogP1 := by
  have hBridge1 : q11EdgeS002G014082E2LogP1 = N3.frac (1405739880445074488521) (56351500140603940814025) := rfl
  have hBridge2 : q11EdgeS002G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt4 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge8 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge10 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1405739880445074488521 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 1 * 56351500140603940814025 := rfl
  have hBridge15 : (q11EdgeS002G014082E2LogP0 * (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1405739880445074488521 : Int) * 56351500140603940814025 = (1405739880445074488521 : Int) * 56351500140603940814025 := rfl
  have hBridge19 : (q11EdgeS002G014082E2LogP0 * (q11EdgeS002G014082E2LogY ^ 2)) = q11EdgeS002G014082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 0 q11EdgeS002G014082E2LogP0 q11EdgeS002G014082E2LogP1 q11EdgeS002G014082E2LogP0_exact hBridge19
theorem q11EdgeS002G014082E2LogP2_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082E2LogP2 := by
  have hBridge1 : q11EdgeS002G014082E2LogP2 = N3.frac (1976104611473732316367235135292229760767441) (3175491568096485961332527747433845179636700625) := rfl
  have hBridge2 : q11EdgeS002G014082E2LogP1 = N3.frac (1405739880445074488521) (56351500140603940814025) := rfl
  have hBridge3 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt4 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge8 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge10 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge9.trans hBridge8
  have hInt11 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3175491568096485961332527747433845179636700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1405739880445074488521 : Int) * (1405739880445074488521 : Int) * (3175491568096485961332527747433845179636700625 : Int) = (1976104611473732316367235135292229760767441 : Int) * 56351500140603940814025 * 56351500140603940814025 := rfl
  have hBridge15 : (q11EdgeS002G014082E2LogP1 * (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (1976104611473732316367235135292229760767441) (3175491568096485961332527747433845179636700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3175491568096485961332527747433845179636700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3175491568096485961332527747433845179636700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1976104611473732316367235135292229760767441 : Int) * 3175491568096485961332527747433845179636700625 = (1976104611473732316367235135292229760767441 : Int) * 3175491568096485961332527747433845179636700625 := rfl
  have hBridge19 : (q11EdgeS002G014082E2LogP1 * (q11EdgeS002G014082E2LogY ^ 2)) = q11EdgeS002G014082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 1 q11EdgeS002G014082E2LogP1 q11EdgeS002G014082E2LogP2 q11EdgeS002G014082E2LogP1_exact hBridge19
theorem q11EdgeS002G014082E2LogP3_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082E2LogP3 := by
  have hBridge1 : q11EdgeS002G014082E2LogP3 = N3.frac (2777889060280044838777859993751498563476780615886262995505044761) (178943713546075757146103687397301362762531956481451198829227726265625) := rfl
  have hBridge2 : q11EdgeS002G014082E2LogP2 = N3.frac (1976104611473732316367235135292229760767441) (3175491568096485961332527747433845179636700625) := rfl
  have hBridge3 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt4 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge8 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge10 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge9.trans hBridge8
  have hInt11 : (3175491568096485961332527747433845179636700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178943713546075757146103687397301362762531956481451198829227726265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1976104611473732316367235135292229760767441 : Int) * (1405739880445074488521 : Int) * (178943713546075757146103687397301362762531956481451198829227726265625 : Int) = (2777889060280044838777859993751498563476780615886262995505044761 : Int) * 3175491568096485961332527747433845179636700625 * 56351500140603940814025 := rfl
  have hBridge15 : (q11EdgeS002G014082E2LogP2 * (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (2777889060280044838777859993751498563476780615886262995505044761) (178943713546075757146103687397301362762531956481451198829227726265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178943713546075757146103687397301362762531956481451198829227726265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178943713546075757146103687397301362762531956481451198829227726265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2777889060280044838777859993751498563476780615886262995505044761 : Int) * 178943713546075757146103687397301362762531956481451198829227726265625 = (2777889060280044838777859993751498563476780615886262995505044761 : Int) * 178943713546075757146103687397301362762531956481451198829227726265625 := rfl
  have hBridge19 : (q11EdgeS002G014082E2LogP2 * (q11EdgeS002G014082E2LogY ^ 2)) = q11EdgeS002G014082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 2 q11EdgeS002G014082E2LogP2 q11EdgeS002G014082E2LogP3 q11EdgeS002G014082E2LogP2_exact hBridge19
theorem q11EdgeS002G014082E2LogP4_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082E2LogP4 := by
  have hBridge1 : q11EdgeS002G014082E2LogP4 = N3.frac (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481) (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625) := rfl
  have hBridge2 : q11EdgeS002G014082E2LogP3 = N3.frac (2777889060280044838777859993751498563476780615886262995505044761) (178943713546075757146103687397301362762531956481451198829227726265625) := rfl
  have hBridge3 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt4 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge8 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge10 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge9.trans hBridge8
  have hInt11 : (178943713546075757146103687397301362762531956481451198829227726265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2777889060280044838777859993751498563476780615886262995505044761 : Int) * (1405739880445074488521 : Int) * (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 : Int) = (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481 : Int) * 178943713546075757146103687397301362762531956481451198829227726265625 * 56351500140603940814025 := rfl
  have hBridge15 : (q11EdgeS002G014082E2LogP3 * (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481) (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481 : Int) * 10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 = (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481 : Int) * 10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 := rfl
  have hBridge19 : (q11EdgeS002G014082E2LogP3 * (q11EdgeS002G014082E2LogY ^ 2)) = q11EdgeS002G014082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 3 q11EdgeS002G014082E2LogP3 q11EdgeS002G014082E2LogP4 q11EdgeS002G014082E2LogP3_exact hBridge19
theorem q11EdgeS002G014082E2LogP5_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082E2LogP5 := by
  have hBridge1 : q11EdgeS002G014082E2LogP5 = N3.frac (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601) (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625) := rfl
  have hBridge2 : q11EdgeS002G014082E2LogP4 = N3.frac (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481) (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625) := rfl
  have hBridge3 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt4 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge8 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge10 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge9.trans hBridge8
  have hInt11 : (10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3904989435487750550730430547915034283899918444878975821025008031557265799077285688481 : Int) * (1405739880445074488521 : Int) * (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 : Int) = (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601 : Int) * 10083746699051879337292941352938680051158790651034016510795877564583484784650461435875390625 * 56351500140603940814025 := rfl
  have hBridge15 : (q11EdgeS002G014082E2LogP4 * (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601) (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601 : Int) * 568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 = (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601 : Int) * 568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 := rfl
  have hBridge19 : (q11EdgeS002G014082E2LogP4 * (q11EdgeS002G014082E2LogY ^ 2)) = q11EdgeS002G014082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 4 q11EdgeS002G014082E2LogP4 q11EdgeS002G014082E2LogP5 q11EdgeS002G014082E2LogP4_exact hBridge19
theorem q11EdgeS002G014082E2LogP6_exact : (q11EdgeS002G014082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082E2LogP6 := by
  have hBridge1 : q11EdgeS002G014082E2LogP6 = N3.frac (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121) (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625) := rfl
  have hBridge2 : q11EdgeS002G014082E2LogP5 = N3.frac (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601) (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625) := rfl
  have hBridge3 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hInt4 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge8 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge10 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge9.trans hBridge8
  have hInt11 : (568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5489399382181829376333348453301596983508754953586893792178720162569378525118274797096567603829674416426601 : Int) * (1405739880445074488521 : Int) * (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 : Int) = (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121 : Int) * 568234253529436502532573590573806594854870169789979941223196249731544454380887131765709677331916641252527353515625 * 56351500140603940814025 := rfl
  have hBridge15 : (q11EdgeS002G014082E2LogP5 * (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121) (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121 : Int) * 32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 = (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121 : Int) * 32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 := rfl
  have hBridge19 : (q11EdgeS002G014082E2LogP5 * (q11EdgeS002G014082E2LogY ^ 2)) = q11EdgeS002G014082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2LogY ^ 2) 5 q11EdgeS002G014082E2LogP5 q11EdgeS002G014082E2LogP6 q11EdgeS002G014082E2LogP5_exact hBridge19
def q11EdgeS002G014082E2LogPositive : QI := ⟨((-1874498670523 : Rat) / 1099511627776), ((-1874498670349 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082E2LogPositive_exact : logPos q11EdgeS002G014082E2LogArgument q11EdgeS002G014082E2LogK = q11EdgeS002G014082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082E2LogArgument q11EdgeS002G014082E2LogK q11EdgeS002G014082E2LogDown q11EdgeS002G014082E2LogUp q11EdgeS002G014082E2LogY q11EdgeS002G014082E2LogH0 q11EdgeS002G014082E2LogP6 q11EdgeS002G014082E2LogPositive
    q11EdgeS002G014082E2LogDown_exact q11EdgeS002G014082E2LogUp_exact q11EdgeS002G014082E2LogY_exact q11EdgeS002G014082E2LogH0_exact q11EdgeS002G014082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E2LogDown = N3.frac (99945755683) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G014082E2LogUp = N3.frac (799566045465) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082E2LogY = N3.frac (-37493197789) (237384709155) := rfl
  have hBridge7 : q11EdgeS002G014082E2LogH0 = N3.frac (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532) (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125) := rfl
  have hBridge8 : q11EdgeS002G014082E2LogP6 = N3.frac (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121) (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (99945755683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99945755682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (237384709155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237384709154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37493197789 : Int) * 1 < (0 : Int) * 237384709155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37493197788 rfl
  have hBridge16 : q11EdgeS002G014082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082E2LogY) = N3.frac (37493197789) (237384709155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37493197789) (237384709155))
  have hInt18 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37493197789 : Int) * (44123410297949663024794733287992950232480398261747554470854074351215502097727684460922294969973613574638556582145532 : Int) * (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) = (-1654327749426226136954528946292221981904021104093192852562783045406634672713048480954341446669020509864978716119850257258628748 : Int) * 237384709155 * 43754037521766610695008166474183107803825003073828455474186111229328922987328309145959645154557581376444606220703125 := rfl
  have hBridge22 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0) = N3.frac (-1654327749426226136954528946292221981904021104093192852562783045406634672713048480954341446669020509864978716119850257258628748) (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1654327749426226136954528946292221981904021104093192852562783045406634672713048480954341446669020509864978716119850257258628748 : Int) * (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) = (-3308655498852452273909057892584443963808042208186385705125566090813269345426096961908682893338041019729957432239700514517257496 : Int) * 1 * 10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) = N3.frac (-3308655498852452273909057892584443963808042208186385705125566090813269345426096961908682893338041019729957432239700514517257496) (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7601260785538343415535723625209576024425413814727921927007051130307176808893167314605924716732009161523530826426492149576188688462660144031982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37493197789 : Int) * (7716667631223550587979387205434030032654433898592281231883270868766952606150296715321410798167093936705791020240908600613547121 : Int) * (7601260785538343415535723625209576024425413814727921927007051130307176808893167314605924716732009161523530826426492149576188688462660144031982421875 : Int) = (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * 237384709155 * 32020852617660016424218887154419236478666501474341442095514785686985361080735980964518854781129085574119782763421066945158305508056640625 := rfl
  have hBridge32 : ((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) = N3.frac (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469) (7601260785538343415535723625209576024425413814727921927007051130307176808893167314605924716732009161523530826426492149576188688462660144031982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (237384709155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37493197789 : Int) * (-37493197789 : Int) * (56351500140603940814025 : Int) = (1405739880445074488521 : Int) * 237384709155 * 237384709155 := rfl
  have hBridge37 : (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) = N3.frac (1405739880445074488521) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082E2LogY ^ 2) = (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogY) := pow_two q11EdgeS002G014082E2LogY
  have hBridge39 : (q11EdgeS002G014082E2LogY ^ 2) = N3.frac (1405739880445074488521) (56351500140603940814025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 56351500140603940814025 - (1405739880445074488521 : Int) * 1) * (56351500140603940814025 : Int) = (54945760260158866325504 : Int) * 1 * 56351500140603940814025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2)) = N3.frac (54945760260158866325504) (56351500140603940814025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7601260785538343415535723625209576024425413814727921927007051130307176808893167314605924716732009161523530826426492149576188688462660144031982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56351500140603940814025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7411640360150676276306876173524736608322740075674274749551785464437109657662470307321390439662446792979133931140899503354358089760165068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54945760260158866325504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * 56351500140603940814025 * (7411640360150676276306876173524736608322740075674274749551785464437109657662470307321390439662446792979133931140899503354358089760165068800000000000 : Int) = (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * 7601260785538343415535723625209576024425413814727921927007051130307176808893167314605924716732009161523530826426492149576188688462660144031982421875 * (54945760260158866325504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))) = N3.frac (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469) (7411640360150676276306876173524736608322740075674274749551785464437109657662470307321390439662446792979133931140899503354358089760165068800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7411640360150676276306876173524736608322740075674274749551785464437109657662470307321390439662446792979133931140899503354358089760165068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * (3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 : Int) = (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * 1 * 7411640360150676276306876173524736608322740075674274749551785464437109657662470307321390439662446792979133931140899503354358089760165068800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2)))) = N3.frac (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469) (3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G014082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G014082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G014082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G014082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((799566045465 : Int) * 137438953472 - (99945755683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G014082E2LogUp - q11EdgeS002G014082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (799566045464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (99945755683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (799566045464 : Int) = (1 : Int) * 1099511627776 * (99945755683 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082E2LogUp - q11EdgeS002G014082E2LogDown) / q11EdgeS002G014082E2LogDown) = N3.frac (1) (799566045464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (57069630773160207327562946536140471884085098582691915571548748076165744364001021366374706385400840305939331269784926175828557291153271029760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3308655498852452273909057892584443963808042208186385705125566090813269345426096961908682893338041019729957432239700514517257496 : Int) * 3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 - (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * 10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375) * (57069630773160207327562946536140471884085098582691915571548748076165744364001021366374706385400840305939331269784926175828557291153271029760000000000 : Int) = (-18179659186795885374525380010739474639210463016880587288109211931748271196137780424627577186496373630516380734219284478130737953674342292670569536021 : Int) * 10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 * 3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) = N3.frac (-18179659186795885374525380010739474639210463016880587288109211931748271196137780424627577186496373630516380734219284478130737953674342292670569536021) (57069630773160207327562946536140471884085098582691915571548748076165744364001021366374706385400840305939331269784926175828557291153271029760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (57069630773160207327562946536140471884085098582691915571548748076165744364001021366374706385400840305939331269784926175828557291153271029760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2786603065095713248416159498834983978715092704233003690017028714656530486523487371405014960224650405563443909657467098429128773982093312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18179659186795885374525380010739474639210463016880587288109211931748271196137780424627577186496373630516380734219284478130737953674342292670569536021 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 57069630773160207327562946536140471884085098582691915571548748076165744364001021366374706385400840305939331269784926175828557291153271029760000000000) * (2786603065095713248416159498834983978715092704233003690017028714656530486523487371405014960224650405563443909657467098429128773982093312000000000000000000000 : Int) = (-4750730787051858608029930618271829928513581281220874188183610044089535407769165200047754362996043608481694235440750747592269623877452040361765928284402215457 : Int) * 57069630773160207327562946536140471884085098582691915571548748076165744364001021366374706385400840305939331269784926175828557291153271029760000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogK : Rat) * L2.hi)) = N3.frac (-4750730787051858608029930618271829928513581281220874188183610044089535407769165200047754362996043608481694235440750747592269623877452040361765928284402215457) (2786603065095713248416159498834983978715092704233003690017028714656530486523487371405014960224650405563443909657467098429128773982093312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3308655498852452273909057892584443963808042208186385705125566090813269345426096961908682893338041019729957432239700514517257496 : Int) * 3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 + (289322545769438694269958410348354063605678818847746768895712047642941216609182092608582681762199211640252869823592488591874928960524515469 : Int) * 10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375) * (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 : Int) = (-30299431963141251608044447045374592667468596429709466112664352416267233547891984921774614556920045053734408359499160145940148841740990801144024099293 : Int) * 10386539471461523861624626008823778862225009151197748895102537624514725889176324417111556808381656477747547415670115067724609375 * 3705820180075338138153438086762368304161370037837137374775892732218554828831235153660695219831223396489566965570449751677179044880082534400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) = N3.frac (-30299431963141251608044447045374592667468596429709466112664352416267233547891984921774614556920045053734408359499160145940148841740990801144024099293) (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (799566045464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30299431963141251608044447045374592667468596429709466112664352416267233547891984921774614556920045053734408359499160145940148841740990801144024099293 : Int) * 799566045464 + (1 : Int) * 95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000) * (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 : Int) = (-30299431963022292015115006057886588939105585396001752768403832280978472124788250853602836333589430655666020750810540764888115609366500074744024099293 : Int) * 95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 * 799566045464 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogUp - q11EdgeS002G014082E2LogDown) / q11EdgeS002G014082E2LogDown)) = N3.frac (-30299431963022292015115006057886588939105585396001752768403832280978472124788250853602836333589430655666020750810540764888115609366500074744024099293) (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (928867688365237749472053166278327992905030901411001230005676238218843495507829123801671653408216801854481303219155699476376257994031104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30299431963022292015115006057886588939105585396001752768403832280978472124788250853602836333589430655666020750810540764888115609366500074744024099293 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000) * (928867688365237749472053166278327992905030901411001230005676238218843495507829123801671653408216801854481303219155699476376257994031104000000000000000000000 : Int) = (-1583576928871086492950560928135632084074803173291856881561934422894321507140373956516272826808077080433847334722051002781248936302347097760956282881462415861 : Int) * 95116051288600345545938244226900786473475164304486525952581246793609573940001702277291177309001400509898885449641543626380928818588785049600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogUp - q11EdgeS002G014082E2LogDown) / q11EdgeS002G014082E2LogDown)) + ((q11EdgeS002G014082E2LogK : Rat) * L2.lo)) = N3.frac (-1583576928871086492950560928135632084074803173291856881561934422894321507140373956516272826808077080433847334722051002781248936302347097760956282881462415861) (928867688365237749472053166278327992905030901411001230005676238218843495507829123801671653408216801854481303219155699476376257994031104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2786603065095713248416159498834983978715092704233003690017028714656530486523487371405014960224650405563443909657467098429128773982093312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1874498670523 : Int) * 2786603065095713248416159498834983978715092704233003690017028714656530486523487371405014960224650405563443909657467098429128773982093312000000000000000000000 ≤ (-4750730787051858608029930618271829928513581281220874188183610044089535407769165200047754362996043608481694235440750747592269623877452040361765928284402215457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284627661342057371293622717244733241015272116409908513473717484232699947121396924847022431539902674427753036350981662822296310992134454121241011773262266368 rfl
  have hInt115 : (-4750730787051858608029930618271829928513581281220874188183610044089535407769165200047754362996043608481694235440750747592269623877452040361765928284402215457 : Int) * 1099511627776 < ((-1874498670523 : Int)+1) * 2786603065095713248416159498834983978715092704233003690017028714656530486523487371405014960224650405563443909657467098429128773982093312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501975403753655877122536781590250737699820587823095176543311230423830539402090446557992528684747731135690873306485435606832462989958857878758988226737733631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogK : Rat) * L2.hi))) = N3.frac (-1874498670523) 1099511627776 := root129_rdn_cert (-1874498670523 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (928867688365237749472053166278327992905030901411001230005676238218843495507829123801671653408216801854481303219155699476376257994031104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1874498670349 : Int)-1) * 928867688365237749472053166278327992905030901411001230005676238218843495507829123801671653408216801854481303219155699476376257994031104000000000000000000000 < (-1583576928871086492950560928135632084074803173291856881561934422894321507140373956516272826808077080433847334722051002781248936302347097760956282881462415861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149046621231679486559091053926534507643976336064872817909383101173714722674473384722679788457453786721110728787365642057666736044118870628935481306449444863 rfl
  have hInt119 : (-1583576928871086492950560928135632084074803173291856881561934422894321507140373956516272826808077080433847334722051002781248936302347097760956282881462415861 : Int) * 1099511627776 ≤ (-1874498670349 : Int) * 928867688365237749472053166278327992905030901411001230005676238218843495507829123801671653408216801854481303219155699476376257994031104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779821067133558262912962112351793485261054565346128412096293137045128772833355739078991864950763015133370574431790057418709521949912233371064518693550555136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogUp - q11EdgeS002G014082E2LogDown) / q11EdgeS002G014082E2LogDown)) + ((q11EdgeS002G014082E2LogK : Rat) * L2.lo))) = N3.frac (-1874498670349) 1099511627776 := root129_rup_cert (-1874498670349 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082E2LogPositive.lo = N3.frac (-1874498670523) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082E2LogPositive.hi = N3.frac (-1874498670349) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1874498670523 : Int) * 1099511627776 = (-1874498670523 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogK : Rat) * L2.hi))) = q11EdgeS002G014082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1874498670349 : Int) * 1099511627776 = (-1874498670349 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082E2LogY * q11EdgeS002G014082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082E2LogY) * q11EdgeS002G014082E2LogP6) / ((1 : Rat) - (q11EdgeS002G014082E2LogY ^ 2))))) + ((q11EdgeS002G014082E2LogUp - q11EdgeS002G014082E2LogDown) / q11EdgeS002G014082E2LogDown)) + ((q11EdgeS002G014082E2LogK : Rat) * L2.lo))) = q11EdgeS002G014082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082E2LogValue : QI := ⟨((-1874498670523 : Rat) / 1099511627776), ((-1874498670349 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082E2LogValue_exact : logI q11EdgeS002G014082E2LogArgument = q11EdgeS002G014082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082E2LogArgument q11EdgeS002G014082E2LogK q11EdgeS002G014082E2LogPositive q11EdgeS002G014082E2LogValue q11EdgeS002G014082E2LogK_exact q11EdgeS002G014082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E2LogArgument = N3.frac (1121351229399027207059576649502641443441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (1121351229399027207059576649502641443441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121351229399027207059576649502641443440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082E2LogPositive.lo = N3.frac (-1874498670523) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082E2LogPositive.hi = N3.frac (-1874498670349) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082E2LogValue.lo = N3.frac (-1874498670523) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082E2LogValue.hi = N3.frac (-1874498670349) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1874498670523 : Int) * 1099511627776 = (-1874498670523 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082E2LogPositive.lo = q11EdgeS002G014082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1874498670349 : Int) * 1099511627776 = (-1874498670349 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082E2LogPositive.hi = q11EdgeS002G014082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082E2AtanMagnitude : Rat := ((30864404803324266521 : Rat) / 12989986356250000000)
def q11EdgeS002G014082E2AtanReduced : Rat := ((12989986356250000000 : Rat) / 30864404803324266521)
def q11EdgeS002G014082E2AtanRatio : Rat := ((-4884432090824266521 : Rat) / 74718795962898533042)
def q11EdgeS002G014082E2AtanDown : Rat := ((-71876022757 : Rat) / 1099511627776)
def q11EdgeS002G014082E2AtanUp : Rat := ((-17969005689 : Rat) / 274877906944)
def q11EdgeS002G014082E2AtanIndex : Nat := 2
theorem q11EdgeS002G014082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082E2AtanArgument = q11EdgeS002G014082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082E2AtanArgument = N3.frac (30864404803324266521) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (30864404803324266521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30864404803324266521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082E2AtanMagnitude = N3.frac (30864404803324266521) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30864404803324266521 : Int) * 12989986356250000000 = (30864404803324266521 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082E2AtanArgument = q11EdgeS002G014082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082E2AtanMagnitude = q11EdgeS002G014082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G014082E2AtanMagnitude = N3.frac (30864404803324266521) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (30864404803324266521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17874418447074266520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (30864404803324266521 : Int) = (12989986356250000000 : Int) * 1 * (30864404803324266521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082E2AtanMagnitude) = N3.frac (12989986356250000000) (30864404803324266521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082E2AtanReduced = N3.frac (12989986356250000000) (30864404803324266521) := rfl
  have hInt14 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 30864404803324266521 = (12989986356250000000 : Int) * 30864404803324266521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082E2AtanMagnitude) = q11EdgeS002G014082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082E2AtanIndex_exact : atIdx q11EdgeS002G014082E2AtanReduced = q11EdgeS002G014082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G014082E2AtanReduced = N3.frac (12989986356250000000) (30864404803324266521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (30864404803324266521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30864404803324266520 rfl
  have hInt12 : (1 : Int) * 30864404803324266521 ≤ (12989986356250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73055486046675733479 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G014082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (30864404803324266521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30864404803324266520 rfl
  have hInt24 : (3 : Int) * 30864404803324266521 ≤ (12989986356250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11326676440027200437 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G014082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30864404803324266521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30864404803324266520 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (12989986356250000000 : Int) * 8 < (5 : Int) * 30864404803324266521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50402133166621332604 rfl
  have hBridge37 : q11EdgeS002G014082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G014082E2AtanIndex]
theorem q11EdgeS002G014082E2AtanRatio_exact : (q11EdgeS002G014082E2AtanReduced - (q11EdgeS002G014082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082E2AtanReduced * ((q11EdgeS002G014082E2AtanIndex : Rat) / 4)) = q11EdgeS002G014082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G014082E2AtanReduced = N3.frac (12989986356250000000) (30864404803324266521) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G014082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G014082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G014082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61728809606648533042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 2 - (1 : Int) * 30864404803324266521) * (61728809606648533042 : Int) = (-4884432090824266521 : Int) * 30864404803324266521 * 2 := rfl
  have hBridge16 : (q11EdgeS002G014082E2AtanReduced - ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4884432090824266521) (61728809606648533042) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (1 : Int) * (30864404803324266521 : Int) = (6494993178125000000 : Int) * 30864404803324266521 * 2 := rfl
  have hBridge22 : (q11EdgeS002G014082E2AtanReduced * ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6494993178125000000) (30864404803324266521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30864404803324266521 + (6494993178125000000 : Int) * 1) * (30864404803324266521 : Int) = (37359397981449266521 : Int) * 1 * 30864404803324266521 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082E2AtanReduced * ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37359397981449266521) (30864404803324266521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61728809606648533042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30864404803324266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74718795962898533042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37359397981449266521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4884432090824266521 : Int) * 30864404803324266521 * (74718795962898533042 : Int) = (-4884432090824266521 : Int) * 61728809606648533042 * (37359397981449266521 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082E2AtanReduced - ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082E2AtanReduced * ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4884432090824266521) (74718795962898533042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082E2AtanRatio = N3.frac (-4884432090824266521) (74718795962898533042) := rfl
  have hInt35 : (74718795962898533042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74718795962898533042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4884432090824266521 : Int) * 74718795962898533042 = (-4884432090824266521 : Int) * 74718795962898533042 := rfl
  have hBridge38 : ((q11EdgeS002G014082E2AtanReduced - ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082E2AtanReduced * ((q11EdgeS002G014082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082E2AtanDown_exact : rdn q11EdgeS002G014082E2AtanRatio = q11EdgeS002G014082E2AtanDown := by
  have hBridge1 : q11EdgeS002G014082E2AtanRatio = N3.frac (-4884432090824266521) (74718795962898533042) := rfl
  have hInt2 : 0 < (74718795962898533042 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71876022757 : Int) * 74718795962898533042 ≤ (-4884432090824266521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61414332542737949498 rfl
  have hInt4 : (-4884432090824266521 : Int) * 1099511627776 < ((-71876022757 : Int)+1) * 74718795962898533042 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13304463420160583543 rfl
  have hBridge5 : (rdn q11EdgeS002G014082E2AtanRatio) = N3.frac (-71876022757) 1099511627776 := root129_rdn_cert (-71876022757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71876022757 : Int) * 1099511627776 = (-71876022757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082E2AtanRatio) = q11EdgeS002G014082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082E2AtanUp_exact : rup q11EdgeS002G014082E2AtanRatio = q11EdgeS002G014082E2AtanUp := by
  have hBridge1 : q11EdgeS002G014082E2AtanRatio = N3.frac (-4884432090824266521) (74718795962898533042) := rfl
  have hInt2 : 0 < (74718795962898533042 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71876022756 : Int)-1) * 74718795962898533042 < (-4884432090824266521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61414332542737949497 rfl
  have hInt4 : (-4884432090824266521 : Int) * 1099511627776 ≤ (-71876022756 : Int) * 74718795962898533042 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13304463420160583544 rfl
  have hBridge5 : (rup q11EdgeS002G014082E2AtanRatio) = N3.frac (-71876022756) 1099511627776 := root129_rup_cert (-71876022756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082E2AtanUp = N3.frac (-17969005689) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71876022756 : Int) * 274877906944 = (-17969005689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082E2AtanRatio) = q11EdgeS002G014082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082E2AtanH0 : Rat := ((116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929 : Rat) / (45 * 2 ^ 400))
def q11EdgeS002G014082E2AtanH1 : Rat := ((31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959 : Rat) / (45 * 2 ^ 320))
def q11EdgeS002G014082E2AtanH2 : Rat := ((15853246347975077248032925437496129923898370244282547258747772596468060769 : Rat) / (45 * 2 ^ 240))
def q11EdgeS002G014082E2AtanH3 : Rat := ((13109949040625343213658416443862275888821059862349 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G014082E2AtanH4 : Rat := ((1204698959266785262258045 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G014082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082E2AtanP1 : Rat := ((5166162647364781881049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082E2AtanP2 : Rat := ((26689236499027091665488547774147646785340401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082E2AtanP3 : Rat := ((137880936687958562697168684273225227817996087433214756394555960649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082E2AtanP4 : Rat := ((712315344900999888735752029798912109767040183359110356202369747054856102451637442840801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082E2AtanP5 : Rat := ((3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082E2AtanP6 : Rat := ((19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082E2AtanH6_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 6 0 = q11EdgeS002G014082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082E2AtanH5_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 5 1 = q11EdgeS002G014082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5166162647364781881049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH6)) = q11EdgeS002G014082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E2AtanDown ^ 2) 5 0 q11EdgeS002G014082E2AtanH6 q11EdgeS002G014082E2AtanH5 q11EdgeS002G014082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f44465962ac51697 : q11EdgeS002G014082E2AtanH4 = N3.frac (1204698959266785262258045) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanH4_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 4 2 = q11EdgeS002G014082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH4 = N3.frac (1204698959266785262258045) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f44465962ac51697
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5166162647364781881049 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-469651149760434716459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH5) = N3.frac (-469651149760434716459) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-469651149760434716459 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204698959266785262258045 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH5)) = N3.frac (1204698959266785262258045) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204698959266785262258045 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204698959266785262258045 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH5)) = q11EdgeS002G014082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E2AtanDown ^ 2) 4 1 q11EdgeS002G014082E2AtanH5 q11EdgeS002G014082E2AtanH4 q11EdgeS002G014082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7416b09993f3bb36 : q11EdgeS002G014082E2AtanH3 = N3.frac (13109949040625343213658416443862275888821059862349) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanH3_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 3 3 = q11EdgeS002G014082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH3 = N3.frac (13109949040625343213658416443862275888821059862349) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7416b09993f3bb36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E2AtanH4 = N3.frac (1204698959266785262258045) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f44465962ac51697
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5166162647364781881049 : Int) * (1204698959266785262258045 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-6223670764683292882106721512038755440333289205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH4) = N3.frac (-6223670764683292882106721512038755440333289205) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-6223670764683292882106721512038755440333289205 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13109949040625343213658416443862275888821059862349 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH4)) = N3.frac (13109949040625343213658416443862275888821059862349) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13109949040625343213658416443862275888821059862349 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13109949040625343213658416443862275888821059862349 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH4)) = q11EdgeS002G014082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E2AtanDown ^ 2) 3 2 q11EdgeS002G014082E2AtanH4 q11EdgeS002G014082E2AtanH3 q11EdgeS002G014082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d87e89a9eb7269c5 : q11EdgeS002G014082E2AtanH2 = N3.frac (15853246347975077248032925437496129923898370244282547258747772596468060769) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanH2_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 2 4 = q11EdgeS002G014082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH2 = N3.frac (15853246347975077248032925437496129923898370244282547258747772596468060769) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d87e89a9eb7269c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E2AtanH3 = N3.frac (13109949040625343213658416443862275888821059862349) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7416b09993f3bb36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5166162647364781881049 : Int) * (13109949040625343213658416443862275888821059862349 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-9675447006076343643350413838027343709796965519604672869336643033103443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH3) = N3.frac (-9675447006076343643350413838027343709796965519604672869336643033103443) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-9675447006076343643350413838027343709796965519604672869336643033103443 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15853246347975077248032925437496129923898370244282547258747772596468060769 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH3)) = N3.frac (15853246347975077248032925437496129923898370244282547258747772596468060769) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15853246347975077248032925437496129923898370244282547258747772596468060769 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15853246347975077248032925437496129923898370244282547258747772596468060769 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH3)) = q11EdgeS002G014082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E2AtanDown ^ 2) 2 3 q11EdgeS002G014082E2AtanH3 q11EdgeS002G014082E2AtanH2 q11EdgeS002G014082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de45147b9ad90899 : q11EdgeS002G014082E2AtanH1 = N3.frac (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanH1_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 1 5 = q11EdgeS002G014082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH1 = N3.frac (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de45147b9ad90899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E2AtanH2 = N3.frac (15853246347975077248032925437496129923898370244282547258747772596468060769) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d87e89a9eb7269c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-5166162647364781881049 : Int) * (15853246347975077248032925437496129923898370244282547258747772596468060769 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-81900449122380985189274791912037172496078912530486105678969824008810750681312409563965061466681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH2) = N3.frac (-81900449122380985189274791912037172496078912530486105678969824008810750681312409563965061466681) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-81900449122380985189274791912037172496078912530486105678969824008810750681312409563965061466681 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH2)) = N3.frac (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH2)) = q11EdgeS002G014082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E2AtanDown ^ 2) 1 4 q11EdgeS002G014082E2AtanH2 q11EdgeS002G014082E2AtanH1 q11EdgeS002G014082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b39fcbf975be3ccc : q11EdgeS002G014082E2AtanH0 = N3.frac (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanH0_exact : hsum (-q11EdgeS002G014082E2AtanDown ^ 2) 0 6 = q11EdgeS002G014082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge8 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (-5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082E2AtanH0 = N3.frac (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b39fcbf975be3ccc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082E2AtanH1 = N3.frac (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de45147b9ad90899
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-5166162647364781881049 : Int) * (31957905089691270250736050800631244546544488922819305443526654293324485136028295840780466242581959 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-165099735562391889864337902523253290085332479459064783415061539379076474753744533399355346427361118902109765146571394991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH1) = N3.frac (-165099735562391889864337902523253290085332479459064783415061539379076474753744533399355346427361118902109765146571394991) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-165099735562391889864337902523253290085332479459064783415061539379076474753744533399355346427361118902109765146571394991 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH1)) = N3.frac (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082E2AtanDown ^ 2)) * q11EdgeS002G014082E2AtanH1)) = q11EdgeS002G014082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082E2AtanDown ^ 2) 0 5 q11EdgeS002G014082E2AtanH1 q11EdgeS002G014082E2AtanH0 q11EdgeS002G014082E2AtanH1_exact hBridge33
theorem q11EdgeS002G014082E2AtanP0_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d342a27777431d82 : q11EdgeS002G014082E2AtanP1 = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanP1_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP1 = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d342a27777431d82
  have hBridge2 : q11EdgeS002G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge10 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5166162647364781881049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E2AtanP0 * (q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5166162647364781881049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5166162647364781881049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E2AtanP0 * (q11EdgeS002G014082E2AtanDown ^ 2)) = q11EdgeS002G014082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2AtanDown ^ 2) 0 q11EdgeS002G014082E2AtanP0 q11EdgeS002G014082E2AtanP1 q11EdgeS002G014082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_74c0023d3cb28504 : q11EdgeS002G014082E2AtanP2 = N3.frac (26689236499027091665488547774147646785340401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanP2_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP2 = N3.frac (26689236499027091665488547774147646785340401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74c0023d3cb28504
  have hBridge2 : q11EdgeS002G014082E2AtanP1 = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d342a27777431d82
  have hBridge3 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge10 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5166162647364781881049 : Int) * (5166162647364781881049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26689236499027091665488547774147646785340401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E2AtanP1 * (q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (26689236499027091665488547774147646785340401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26689236499027091665488547774147646785340401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26689236499027091665488547774147646785340401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E2AtanP1 * (q11EdgeS002G014082E2AtanDown ^ 2)) = q11EdgeS002G014082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2AtanDown ^ 2) 1 q11EdgeS002G014082E2AtanP1 q11EdgeS002G014082E2AtanP2 q11EdgeS002G014082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3812f2c859d8501a : q11EdgeS002G014082E2AtanP3 = N3.frac (137880936687958562697168684273225227817996087433214756394555960649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanP3_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP3 = N3.frac (137880936687958562697168684273225227817996087433214756394555960649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3812f2c859d8501a
  have hBridge2 : q11EdgeS002G014082E2AtanP2 = N3.frac (26689236499027091665488547774147646785340401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74c0023d3cb28504
  have hBridge3 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge10 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26689236499027091665488547774147646785340401 : Int) * (5166162647364781881049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (137880936687958562697168684273225227817996087433214756394555960649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E2AtanP2 * (q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (137880936687958562697168684273225227817996087433214756394555960649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137880936687958562697168684273225227817996087433214756394555960649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (137880936687958562697168684273225227817996087433214756394555960649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E2AtanP2 * (q11EdgeS002G014082E2AtanDown ^ 2)) = q11EdgeS002G014082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2AtanDown ^ 2) 2 q11EdgeS002G014082E2AtanP2 q11EdgeS002G014082E2AtanP3 q11EdgeS002G014082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_298378e453a502fe : q11EdgeS002G014082E2AtanP4 = N3.frac (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanP4_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP4 = N3.frac (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_298378e453a502fe
  have hBridge2 : q11EdgeS002G014082E2AtanP3 = N3.frac (137880936687958562697168684273225227817996087433214756394555960649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3812f2c859d8501a
  have hBridge3 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge10 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137880936687958562697168684273225227817996087433214756394555960649 : Int) * (5166162647364781881049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E2AtanP3 * (q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E2AtanP3 * (q11EdgeS002G014082E2AtanDown ^ 2)) = q11EdgeS002G014082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2AtanDown ^ 2) 3 q11EdgeS002G014082E2AtanP3 q11EdgeS002G014082E2AtanP4 q11EdgeS002G014082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3cbc113c1bbc33c : q11EdgeS002G014082E2AtanP5 = N3.frac (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanP5_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP5 = N3.frac (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3cbc113c1bbc33c
  have hBridge2 : q11EdgeS002G014082E2AtanP4 = N3.frac (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_298378e453a502fe
  have hBridge3 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge10 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (712315344900999888735752029798912109767040183359110356202369747054856102451637442840801 : Int) * (5166162647364781881049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E2AtanP4 * (q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E2AtanP4 * (q11EdgeS002G014082E2AtanDown ^ 2)) = q11EdgeS002G014082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2AtanDown ^ 2) 4 q11EdgeS002G014082E2AtanP4 q11EdgeS002G014082E2AtanP5 q11EdgeS002G014082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1d7d816e970f4ad : q11EdgeS002G014082E2AtanP6 = N3.frac (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanP6_exact : (q11EdgeS002G014082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G014082E2AtanP6 = N3.frac (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a1d7d816e970f4ad
  have hBridge2 : q11EdgeS002G014082E2AtanP5 = N3.frac (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3cbc113c1bbc33c
  have hBridge3 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71876022757 : Int) * (-71876022757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5166162647364781881049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082E2AtanDown ^ 2) = (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanDown) := pow_two q11EdgeS002G014082E2AtanDown
  have hBridge10 : (q11EdgeS002G014082E2AtanDown ^ 2) = N3.frac (5166162647364781881049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3679936927972307269550852139895537994642113927632512992630453503324312716887735218033068660709874607025880249 : Int) * (5166162647364781881049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082E2AtanP5 * (q11EdgeS002G014082E2AtanDown ^ 2)) = N3.frac (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082E2AtanP5 * (q11EdgeS002G014082E2AtanDown ^ 2)) = q11EdgeS002G014082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082E2AtanDown ^ 2) 5 q11EdgeS002G014082E2AtanP5 q11EdgeS002G014082E2AtanP6 q11EdgeS002G014082E2AtanP5_exact hBridge19
def q11EdgeS002G014082E2AtanSeries : QI := ⟨((-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929 : Rat) / (585 * 2 ^ 520)), ((-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS002G014082E2AtanShifted : QI := ⟨((76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519 : Rat) / (55789947509765625 * 2 ^ 520)), ((15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS002G014082E2AtanPositive : QI := ⟨((44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963 : Rat) / (11157989501953125 * 2 ^ 520)), ((224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS002G014082E2AtanValue : QI := ⟨((1289096789571 : Rat) / 1099511627776), ((1289096789573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6250aecb8b2610c3 : q11EdgeS002G014082E2AtanSeries.lo = N3.frac (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c699b1ac9f827c5 : q11EdgeS002G014082E2AtanSeries.hi = N3.frac (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanSeries_exact : atser q11EdgeS002G014082E2AtanRatio = q11EdgeS002G014082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082E2AtanRatio q11EdgeS002G014082E2AtanDown q11EdgeS002G014082E2AtanUp q11EdgeS002G014082E2AtanH0 q11EdgeS002G014082E2AtanP6 q11EdgeS002G014082E2AtanSeries
    q11EdgeS002G014082E2AtanDown_exact q11EdgeS002G014082E2AtanUp_exact q11EdgeS002G014082E2AtanH0_exact q11EdgeS002G014082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E2AtanDown = N3.frac (-71876022757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082E2AtanUp = N3.frac (-17969005689) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G014082E2AtanH0 = N3.frac (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b39fcbf975be3ccc
  have hBridge7 : q11EdgeS002G014082E2AtanP6 = N3.frac (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a1d7d816e970f4ad
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-71876022757 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71876022756 rfl
  have hBridge11 : q11EdgeS002G014082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-71876022757 : Int) * (116036144778348494644652024837612281054751428197855993293964609504950066516004109224934685551178841295713532973627065806929 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (-8340216582723123121955701565574349542633993616127348872605839663530409485052975059356919090515169485147597262565288862769965372283253 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanH0) = N3.frac (-8340216582723123121955701565574349542633993616127348872605839663530409485052975059356919090515169485147597262565288862769965372283253) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G014082E2AtanDown) = N3.frac (71876022757) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-71876022757) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (71876022757 : Int) * (19011152701948837581087589463315723794841336354100949367345184712207023788397078543390259967537217630810425523478679371655236501201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) = N3.frac (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) / (13 : Rat)) = N3.frac (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-8340216582723123121955701565574349542633993616127348872605839663530409485052975059356919090515169485147597262565288862769965372283253 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanH0) - (((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) / (13 : Rat))) = N3.frac (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-8340216582723123121955701565574349542633993616127348872605839663530409485052975059356919090515169485147597262565288862769965372283253 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1366446044242076688227948413075554380153942290991651247002607249048960537510068769937034737358851135676591769278407196321398239518540133831157 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-131075141184416891482182139334706453234120965993797476907945015007249053524907916679901729490931456331222914646843465884459054794140507223695430243780743714799 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanH0) + (((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) / (13 : Rat))) = N3.frac (-131075141184416891482182139334706453234120965993797476907945015007249053524907916679901729490931456331222914646843465884459054794140507223695430243780743714799) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17969005689 : Int) * 1099511627776 - (-71876022757 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G014082E2AtanUp - q11EdgeS002G014082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-131075141184416891482182139334706453234120965993797476907945015007249053524907916679901729490931456331222914646843465884459054794140507223695430243780743714799 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanH0) + (((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G014082E2AtanUp - q11EdgeS002G014082E2AtanDown)) = N3.frac (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G014082E2AtanSeries.lo = N3.frac (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6250aecb8b2610c3
  have hBridge53 : q11EdgeS002G014082E2AtanSeries.hi = N3.frac (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c699b1ac9f827c5
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanH0) - (((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) / (13 : Rat))) = q11EdgeS002G014082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G014082E2AtanDown * q11EdgeS002G014082E2AtanH0) + (((-q11EdgeS002G014082E2AtanDown) * q11EdgeS002G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G014082E2AtanUp - q11EdgeS002G014082E2AtanDown)) = q11EdgeS002G014082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_226a4c963b85830b : q11EdgeS002G014082E2AtanShifted.lo = N3.frac (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ef5ca1a4012a9ec : q11EdgeS002G014082E2AtanShifted.hi = N3.frac (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanShifted_exact : atanS q11EdgeS002G014082E2AtanReduced = q11EdgeS002G014082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082E2AtanReduced q11EdgeS002G014082E2AtanRatio q11EdgeS002G014082E2AtanIndex q11EdgeS002G014082E2AtanSeries q11EdgeS002G014082E2AtanShifted
    q11EdgeS002G014082E2AtanIndex_exact q11EdgeS002G014082E2AtanRatio_exact q11EdgeS002G014082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G014082E2AtanSeries.lo = N3.frac (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6250aecb8b2610c3
  have hBridge9 : q11EdgeS002G014082E2AtanSeries.hi = N3.frac (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c699b1ac9f827c5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((463647609000806116214 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-131075141184417014462326121121608393749478142793691690762751204255861283759560331086350105397120750664349276943445676777718289850788176149536986912392788518929 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G014082E2AtanSeries.lo) = N3.frac (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : ((463647609000806116215 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-131075141182590668580247283879348218854691963704934546994486006883996446703527074212692166603161077260930771843714967129753031919746670157923046596876563961839 : Int) * 1000000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G014082E2AtanSeries.hi) = N3.frac (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G014082E2AtanShifted.lo = N3.frac (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_226a4c963b85830b
  have hBridge21 : q11EdgeS002G014082E2AtanShifted.hi = N3.frac (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ef5ca1a4012a9ec
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G014082E2AtanSeries.lo) = q11EdgeS002G014082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt27 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt28 : (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G014082E2AtanSeries.hi) = q11EdgeS002G014082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G014082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_44e3c987d5f1fc21 : q11EdgeS002G014082E2AtanPositive.lo = N3.frac (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cced25255e43646 : q11EdgeS002G014082E2AtanPositive.hi = N3.frac (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082E2AtanPositive_exact : atanP q11EdgeS002G014082E2AtanMagnitude = q11EdgeS002G014082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082E2AtanMagnitude q11EdgeS002G014082E2AtanReduced q11EdgeS002G014082E2AtanShifted q11EdgeS002G014082E2AtanPositive
    q11EdgeS002G014082E2AtanReduced_exact q11EdgeS002G014082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E2AtanMagnitude = N3.frac (30864404803324266521) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (30864404803324266521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17874418447074266520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082E2AtanShifted.lo = N3.frac (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_226a4c963b85830b
  have hBridge24 : q11EdgeS002G014082E2AtanShifted.hi = N3.frac (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ef5ca1a4012a9ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) - (15257026912214677488326908890716024689024597002062048967862215846720018646978186301632681312387989535810352764282970451095682077720742544378637918746194385392848438274960653 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963 : Int) * 100000000000000000000 * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082E2AtanShifted.hi) = N3.frac (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (76285134560899213525381760625049966524077835677072744526094249247298980689087752965504628354627984807627627297727090461836736623218703514874356576667245342014254979835043519 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082E2AtanShifted.lo) = N3.frac (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082E2AtanPositive.lo = N3.frac (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44e3c987d5f1fc21
  have hBridge46 : q11EdgeS002G014082E2AtanPositive.hi = N3.frac (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cced25255e43646
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082E2AtanShifted.hi) = q11EdgeS002G014082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082E2AtanShifted.lo) = q11EdgeS002G014082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082E2AtanValue_exact : atanI q11EdgeS002G014082E2AtanArgument = q11EdgeS002G014082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082E2AtanArgument q11EdgeS002G014082E2AtanMagnitude q11EdgeS002G014082E2AtanPositive q11EdgeS002G014082E2AtanValue
    q11EdgeS002G014082E2AtanMagnitude_exact q11EdgeS002G014082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E2AtanArgument = N3.frac (30864404803324266521) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (30864404803324266521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30864404803324266521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082E2AtanPositive.lo = N3.frac (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44e3c987d5f1fc21
  have hBridge10 : q11EdgeS002G014082E2AtanPositive.hi = N3.frac (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cced25255e43646
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1289096789571 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25279601275987737981730716968911434330584931036684630310237969639237803330269246419167979086293147579473596180222774865157191184614694404662618489528246969273781460861452288 rfl
  have hInt13 : (44902383421448950901213269363479815458844059657501396637041114871910155779475584224623438032287042545973223407140024599320497702694146015120332917561896378616203301289054963 : Int) * 1099511627776 < ((1289096789571 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13019068836397121897423602483971475750349780902019227726716539367486962087665445872966280993919931059191778024069677965650650716972164694061325283267452230726218539138547711 rfl
  have hBridge14 : (rdn q11EdgeS002G014082E2AtanPositive.lo) = N3.frac (1289096789571) 1099511627776 := root129_rdn_cert (1289096789571 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1289096789573 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126410903045979268034632046920873086623735879855759572125649831823970190306351446169228238882283209707536522549831231907617232431993965666350241053856713909155845314829090815 rfl
  have hInt17 : (224511917107418928423276597398738855712244305607066556250445772144319487894104962390944087504195542908593610061393211756210796633963050603390693652412879955499102312304927041 : Int) * 1099511627776 ≤ (1289096789573 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65082447515945031361139550343541463780937679837759718059122713209653636783322015291443061518782183485790348471631032246421977075940329827269477810121782090844154685170909184 rfl
  have hBridge18 : (rup q11EdgeS002G014082E2AtanPositive.hi) = N3.frac (1289096789573) 1099511627776 := root129_rup_cert (1289096789573 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082E2AtanValue.lo = N3.frac (1289096789571) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082E2AtanValue.hi = N3.frac (1289096789573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289096789571 : Int) * 1099511627776 = (1289096789571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082E2AtanPositive.lo) = q11EdgeS002G014082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1289096789573 : Int) * 1099511627776 = (1289096789573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082E2AtanPositive.hi) = q11EdgeS002G014082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082E2 : EV := ⟨⟨((-73401937267 : Rat) / 137438953472), ((-146803874525 : Rat) / 274877906944)⟩, ⟨((-1874498670523 : Rat) / 2199023255552), ((-1874498670349 : Rat) / 2199023255552)⟩, ⟨((1289096789571 : Rat) / 1099511627776), ((1289096789573 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082E2AtU_exact : edge q11EdgeS002G014082E2U q11EdgeS002G014082Y = q11EdgeS002G014082E2 := by
  refine q11Edge082_exact q11EdgeS002G014082E2U q11EdgeS002G014082Y q11EdgeS002G014082E2LogArgument q11EdgeS002G014082E2AtanArgument q11EdgeS002G014082E2LogValue q11EdgeS002G014082E2AtanValue q11EdgeS002G014082E2
    q11EdgeS002G014082E2LogArgument_exact q11EdgeS002G014082E2AtanArgument_exact q11EdgeS002G014082E2LogValue_exact q11EdgeS002G014082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082E2U = N3.frac (30864404803324266521) (78536866429483645000) := rfl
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
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (30864404803324266521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30864404803324266521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082E2LogValue.lo = N3.frac (-1874498670523) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082E2LogValue.hi = N3.frac (-1874498670349) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1874498670523 : Int) * (2199023255552 : Int) = (-1874498670523 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) = N3.frac (-1874498670523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1874498670349 : Int) * (2199023255552 : Int) = (-1874498670349 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) = N3.frac (-1874498670349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082E2AtanValue.lo = N3.frac (1289096789571) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082E2AtanValue.hi = N3.frac (1289096789573) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1874498670523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4073521926075 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4073521926075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30864404803324266521 : Int) * (-4073521926075 : Int) * (6908175827864628130649577881600 : Int) = (-5029073188063837908856422377403 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) - (1 : Rat))) = N3.frac (-5029073188063837908856422377403) (6908175827864628130649577881600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1289096789571 : Int) * (1079402473103848145413996544 : Int) = (209316871355162091133359375 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.lo) = N3.frac (209316871355162091133359375) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6908175827864628130649577881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5029073188063837908856422377403 : Int) * 1079402473103848145413996544 + (209316871355162091133359375 : Int) * 6908175827864628130649577881600) * (6908175827864628130649577881600 : Int) = (-3689445211390800525602922377403 : Int) * 6908175827864628130649577881600 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.lo)) = N3.frac (-3689445211390800525602922377403) (6908175827864628130649577881600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1874498670349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4073521925901 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4073521925901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30864404803324266521 : Int) * (-4073521925901 : Int) * (172704395696615703266239447040000 : Int) = (-125726829696225541285632137060421 : Int) * 78536866429483645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) - (1 : Rat))) = N3.frac (-125726829696225541285632137060421) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1289096789573 : Int) * (1079402473103848145413996544 : Int) = (209316871355486840792265625 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.hi) = N3.frac (209316871355486840792265625) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172704395696615703266239447040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-125726829696225541285632137060421 : Int) * 1079402473103848145413996544 + (209316871355486840792265625 : Int) * 172704395696615703266239447040000) * (172704395696615703266239447040000 : Int) = (-92236130279347646758869637060421 : Int) * 172704395696615703266239447040000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.hi)) = N3.frac (-92236130279347646758869637060421) (172704395696615703266239447040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6908175827864628130649577881600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-587215498136 : Int) * 6908175827864628130649577881600 ≤ (-3689445211390800525602922377403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3934294136404818000923299151872 rfl
  have hInt80 : (-3689445211390800525602922377403 : Int) * 1099511627776 < ((-587215498136 : Int)+1) * 6908175827864628130649577881600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2973881691459810129726278729727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.lo))) = N3.frac (-587215498136) 1099511627776 := root129_rdn_cert (-587215498136 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172704395696615703266239447040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-587215498100 : Int)-1) * 172704395696615703266239447040000 < (-92236130279347646758869637060421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15658390223404300642580697186303 rfl
  have hInt84 : (-92236130279347646758869637060421 : Int) * 1099511627776 ≤ (-587215498100 : Int) * 172704395696615703266239447040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157046005473211402623658749853696 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.hi))) = N3.frac (-587215498100) 1099511627776 := root129_rup_cert (-587215498100 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082E2.g.lo = N3.frac (-73401937267) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-587215498136 : Int) * 137438953472 = (-73401937267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.lo))) = q11EdgeS002G014082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082E2.g.hi = N3.frac (-146803874525) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-587215498100 : Int) * 274877906944 = (-146803874525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082E2AtanValue.hi))) = q11EdgeS002G014082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082E2.l.lo = N3.frac (-1874498670523) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1874498670523 : Int) * 2199023255552 = (-1874498670523 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.lo) = q11EdgeS002G014082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082E2.l.hi = N3.frac (-1874498670349) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1874498670349 : Int) * 2199023255552 = (-1874498670349 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082E2LogValue.hi) = q11EdgeS002G014082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082E2.a.lo = N3.frac (1289096789571) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1289096789571 : Int) * 1099511627776 = (1289096789571 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082E2AtanValue.lo = q11EdgeS002G014082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082E2.a.hi = N3.frac (1289096789573) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1289096789573 : Int) * 1099511627776 = (1289096789573 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082E2AtanValue.hi = q11EdgeS002G014082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082E2_exact : edge (q11EdgeS002G014082X - 2) q11EdgeS002G014082Y = q11EdgeS002G014082E2 := by
  rw [q11EdgeS002G014082E2U_exact]
  exact q11EdgeS002G014082E2AtU_exact

end Li2Lean.P0.Q11Data
end
