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
def q11EdgeS002G014082P05U : Rat := ((59609189768246683573 : Rat) / 39268433214741822500)
def q11EdgeS002G014082P05LogArgument : Rat := ((3595440441210735397633787039913188046329 : Rat) / 1542009847140638784392335330621506250000)
def q11EdgeS002G014082P05AtanArgument : Rat := ((59609189768246683573 : Rat) / 6494993178125000000)
theorem q11EdgeS002G014082P05U_exact : q11EdgeS002G014082X - pinnedEdge 5 = q11EdgeS002G014082P05U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (28 : Int) * 78536866429483645000) * (39268433214741822500 : Int) = (59609189768246683573 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 5) = N3.frac (59609189768246683573) (39268433214741822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P05U = N3.frac (59609189768246683573) (39268433214741822500) := rfl
  have hInt9 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59609189768246683573 : Int) * 39268433214741822500 = (59609189768246683573 : Int) * 39268433214741822500 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 5) = q11EdgeS002G014082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P05LogArgument_exact : q11EdgeS002G014082P05U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P05LogArgument := by
  have hBridge1 : q11EdgeS002G014082P05U = N3.frac (59609189768246683573) (39268433214741822500) := rfl
  have hInt2 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59609189768246683573 : Int) * (59609189768246683573 : Int) * (1542009847140638784392335330621506250000 : Int) = (3553255504826845109655271414913188046329 : Int) * 39268433214741822500 * 39268433214741822500 := rfl
  have hBridge6 : (q11EdgeS002G014082P05U * q11EdgeS002G014082P05U) = N3.frac (3553255504826845109655271414913188046329) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05U ^ 2) = (q11EdgeS002G014082P05U * q11EdgeS002G014082P05U) := pow_two q11EdgeS002G014082P05U
  have hBridge8 : (q11EdgeS002G014082P05U ^ 2) = N3.frac (3553255504826845109655271414913188046329) (1542009847140638784392335330621506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt10 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2597997271250000 : Int) * (2597997271250000 : Int) * (246721575542502205502773652899441 : Int) = (6749589821422446076562500000000 : Int) * 15707373285896729 * 15707373285896729 := rfl
  have hBridge14 : (q11EdgeS002G014082Y * q11EdgeS002G014082Y) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G014082Y ^ 2) = (q11EdgeS002G014082Y * q11EdgeS002G014082Y) := pow_two q11EdgeS002G014082Y
  have hBridge16 : (q11EdgeS002G014082Y ^ 2) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := hBridge15.trans hBridge14
  have hInt17 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3553255504826845109655271414913188046329 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 1542009847140638784392335330621506250000) * (1542009847140638784392335330621506250000 : Int) = (3595440441210735397633787039913188046329 : Int) * 1542009847140638784392335330621506250000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P05U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (3595440441210735397633787039913188046329) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P05LogArgument = N3.frac (3595440441210735397633787039913188046329) (1542009847140638784392335330621506250000) := rfl
  have hInt23 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3595440441210735397633787039913188046329 : Int) * 1542009847140638784392335330621506250000 = (3595440441210735397633787039913188046329 : Int) * 1542009847140638784392335330621506250000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P05U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P05AtanArgument_exact : q11EdgeS002G014082P05U / q11EdgeS002G014082Y = q11EdgeS002G014082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P05U = N3.frac (59609189768246683573) (39268433214741822500) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59609189768246683573 : Int) * 15707373285896729 * (6494993178125000000 : Int) = (59609189768246683573 : Int) * 39268433214741822500 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P05U / q11EdgeS002G014082Y) = N3.frac (59609189768246683573) (6494993178125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P05AtanArgument = N3.frac (59609189768246683573) (6494993178125000000) := rfl
  have hInt10 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59609189768246683573 : Int) * 6494993178125000000 = (59609189768246683573 : Int) * 6494993178125000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P05U / q11EdgeS002G014082Y) = q11EdgeS002G014082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P05LogK : Int := 1
def q11EdgeS002G014082P05LogDown : Rat := ((1281842842773 : Rat) / 1099511627776)
def q11EdgeS002G014082P05LogUp : Rat := ((640921421387 : Rat) / 549755813888)
def q11EdgeS002G014082P05LogY : Rat := ((182331214997 : Rat) / 2381354470549)
theorem q11EdgeS002G014082P05LogK_exact : logRed q11EdgeS002G014082P05LogArgument = q11EdgeS002G014082P05LogK := by
  have hBridge1 : q11EdgeS002G014082P05LogArgument = N3.frac (3595440441210735397633787039913188046329) (1542009847140638784392335330621506250000) := rfl
  have hInt2 : (1542009847140638784392335330621506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-527046110822351624228397497506826662231 : Int) * 3595440441210735397633787039913188046329 + (1228891569497667579890729455342809844458 : Int) * 1542009847140638784392335330621506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P05LogArgument.num = (3595440441210735397633787039913188046329 : Int) ∧ q11EdgeS002G014082P05LogArgument.den = (1542009847140638784392335330621506250000 : Nat) := N3.canonical hInt2 (-527046110822351624228397497506826662231) (1228891569497667579890729455342809844458) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3595440441210735397633787039913188046329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3595440441210735397633787039913188046329 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3595440441210735397633787039913188046329 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1542009847140638784392335330621506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1542009847140638784392335330621506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1542009847140638784392335330621506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3084019694281277568784670661243012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3595440441210735397633787039913188046329 : Int) * 1 * (3084019694281277568784670661243012500000 : Int) = (3595440441210735397633787039913188046329 : Int) * 1542009847140638784392335330621506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P05LogArgument / pow2z (1 : Int)) = N3.frac (3595440441210735397633787039913188046329) (3084019694281277568784670661243012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3084019694281277568784670661243012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3084019694281277568784670661243012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3595440441210735397633787039913188046329 : Int) * 3 ≤ (4 : Int) * 3084019694281277568784670661243012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1549757453492904082237321525232485861013 rfl
  have hBridge42 : (q11EdgeS002G014082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3084019694281277568784670661243012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3084019694281277568784670661243012499999 rfl
  have hInt45 : (2 : Int) * 3084019694281277568784670661243012500000 ≤ (3595440441210735397633787039913188046329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4618281935069651055332019797253539138987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3595440441210735397633787039913188046329 : Int) - (Nat.log2 1542009847140638784392335330621506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G014082P05LogDown_exact : rdn (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK) = q11EdgeS002G014082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogArgument = N3.frac (3595440441210735397633787039913188046329) (1542009847140638784392335330621506250000) := rfl
  have hInt10 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3084019694281277568784670661243012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3595440441210735397633787039913188046329 : Int) * 1 * (3084019694281277568784670661243012500000 : Int) = (3595440441210735397633787039913188046329 : Int) * 1542009847140638784392335330621506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK) = N3.frac (3595440441210735397633787039913188046329) (3084019694281277568784670661243012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3084019694281277568784670661243012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281842842773 : Int) * 3084019694281277568784670661243012500000 ≤ (3595440441210735397633787039913188046329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1844099457127519877969253766410428734304 rfl
  have hInt18 : (3595440441210735397633787039913188046329 : Int) * 1099511627776 < ((1281842842773 : Int)+1) * 3084019694281277568784670661243012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1239920237153757690815416894832583765695 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK)) = N3.frac (1281842842773) 1099511627776 := root129_rdn_cert (1281842842773 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P05LogDown = N3.frac (1281842842773) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281842842773 : Int) * 1099511627776 = (1281842842773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK)) = q11EdgeS002G014082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P05LogUp_exact : rup (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK) = q11EdgeS002G014082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogArgument = N3.frac (3595440441210735397633787039913188046329) (1542009847140638784392335330621506250000) := rfl
  have hInt10 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3084019694281277568784670661243012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3595440441210735397633787039913188046329 : Int) * 1 * (3084019694281277568784670661243012500000 : Int) = (3595440441210735397633787039913188046329 : Int) * 1542009847140638784392335330621506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK) = N3.frac (3595440441210735397633787039913188046329) (3084019694281277568784670661243012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3084019694281277568784670661243012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281842842774 : Int)-1) * 3084019694281277568784670661243012500000 < (3595440441210735397633787039913188046329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1844099457127519877969253766410428734303 rfl
  have hInt18 : (3595440441210735397633787039913188046329 : Int) * 1099511627776 ≤ (1281842842774 : Int) * 3084019694281277568784670661243012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1239920237153757690815416894832583765696 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK)) = N3.frac (1281842842774) 1099511627776 := root129_rup_cert (1281842842774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P05LogUp = N3.frac (640921421387) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281842842774 : Int) * 549755813888 = (640921421387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P05LogArgument / pow2z q11EdgeS002G014082P05LogK)) = q11EdgeS002G014082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P05LogY_exact : logCoordinate q11EdgeS002G014082P05LogDown = q11EdgeS002G014082P05LogY := by
  have hBridge1 : q11EdgeS002G014082P05LogDown = N3.frac (1281842842773) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1281842842773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (182331214997 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P05LogDown - (1 : Rat)) = N3.frac (182331214997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1281842842773 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2381354470549 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P05LogDown + (1 : Rat)) = N3.frac (2381354470549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182331214997 : Int) * 1099511627776 * (2381354470549 : Int) = (182331214997 : Int) * 1099511627776 * (2381354470549 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P05LogDown - (1 : Rat)) / (q11EdgeS002G014082P05LogDown + (1 : Rat))) = N3.frac (182331214997) (2381354470549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P05LogDown = ((q11EdgeS002G014082P05LogDown - (1 : Rat)) / (q11EdgeS002G014082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P05LogDown = N3.frac (182331214997) (2381354470549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt23 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182331214997 : Int) * 2381354470549 = (182331214997 : Int) * 2381354470549 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P05LogDown = q11EdgeS002G014082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P05LogH0 : Rat := ((20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868 : Rat) / 20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465)
def q11EdgeS002G014082P05LogH1 : Rat := ((1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267 : Rat) / 3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465)
def q11EdgeS002G014082P05LogH2 : Rat := ((126911384431518701216143319231543927287659755501241949101730443576185093289568 : Rat) / 631898777480014996624145570261316078547897890433708609171945266636744910956465)
def q11EdgeS002G014082P05LogH3 : Rat := ((3198280531201281308337080536172524215014107040863295 : Rat) / 22285861067084991129642536761843538903562394091181093)
def q11EdgeS002G014082P05LogH4 : Rat := ((62678542306101329331365492 : Rat) / 561414062325967102727778699)
def q11EdgeS002G014082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P05LogP1 : Rat := ((33244671962282237710009 : Rat) / 5670849114403708108361401)
def q11EdgeS002G014082P05LogP2 : Rat := ((1105208213879754729613190236260267124378780081 : Rat) / 32158529678333320533394713942054168692009226682801)
def q11EdgeS002G014082P05LogP3 : Rat := ((36742284520452312734377075616946471995108572295884083388774463530729 : Rat) / 182366169546901874927603339180755001023924355103523408130431534382898964201)
def q11EdgeS002G014082P05LogP4 : Rat := ((1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561 : Rat) / 1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601)
def q11EdgeS002G014082P05LogP5 : Rat := ((40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049 : Rat) / 5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001)
def q11EdgeS002G014082P05LogP6 : Rat := ((1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441 : Rat) / 33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401)
theorem q11EdgeS002G014082P05LogH6_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 6 0 = q11EdgeS002G014082P05LogH6 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P05LogH5_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 5 1 = q11EdgeS002G014082P05LogH5 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33244671962282237710009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5670849114403708108361401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH6)) = q11EdgeS002G014082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 5 0 q11EdgeS002G014082P05LogH6 q11EdgeS002G014082P05LogH5 q11EdgeS002G014082P05LogH6_exact hBridge32
theorem q11EdgeS002G014082P05LogH4_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 4 2 = q11EdgeS002G014082P05LogH4 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH4 = N3.frac (62678542306101329331365492) (561414062325967102727778699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62379340258440789191975411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33244671962282237710009 : Int) * (1 : Int) * (62379340258440789191975411 : Int) = (33244671962282237710009 : Int) * 5670849114403708108361401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH5) = N3.frac (33244671962282237710009) (62379340258440789191975411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62379340258440789191975411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (561414062325967102727778699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62379340258440789191975411 + (33244671962282237710009 : Int) * 9) * (561414062325967102727778699 : Int) = (62678542306101329331365492 : Int) * 9 * 62379340258440789191975411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH5)) = N3.frac (62678542306101329331365492) (561414062325967102727778699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (561414062325967102727778699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561414062325967102727778699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62678542306101329331365492 : Int) * 561414062325967102727778699 = (62678542306101329331365492 : Int) * 561414062325967102727778699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH5)) = q11EdgeS002G014082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 4 1 q11EdgeS002G014082P05LogH5 q11EdgeS002G014082P05LogH4 q11EdgeS002G014082P05LogH5_exact hBridge32
theorem q11EdgeS002G014082P05LogH3_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 3 3 = q11EdgeS002G014082P05LogH3 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH3 = N3.frac (3198280531201281308337080536172524215014107040863295) (22285861067084991129642536761843538903562394091181093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P05LogH4 = N3.frac (62678542306101329331365492) (561414062325967102727778699) := rfl
  have hInt19 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561414062325967102727778699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3183694438154998732806076680263362700508913441597299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33244671962282237710009 : Int) * (62678542306101329331365492 : Int) * (3183694438154998732806076680263362700508913441597299 : Int) = (2083727578040367933000550844165930643599085609428 : Int) * 5670849114403708108361401 * 561414062325967102727778699 := rfl
  have hBridge23 : ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH4) = N3.frac (2083727578040367933000550844165930643599085609428) (3183694438154998732806076680263362700508913441597299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3183694438154998732806076680263362700508913441597299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22285861067084991129642536761843538903562394091181093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3183694438154998732806076680263362700508913441597299 + (2083727578040367933000550844165930643599085609428 : Int) * 7) * (22285861067084991129642536761843538903562394091181093 : Int) = (3198280531201281308337080536172524215014107040863295 : Int) * 7 * 3183694438154998732806076680263362700508913441597299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH4)) = N3.frac (3198280531201281308337080536172524215014107040863295) (22285861067084991129642536761843538903562394091181093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22285861067084991129642536761843538903562394091181093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22285861067084991129642536761843538903562394091181093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3198280531201281308337080536172524215014107040863295 : Int) * 22285861067084991129642536761843538903562394091181093 = (3198280531201281308337080536172524215014107040863295 : Int) * 22285861067084991129642536761843538903562394091181093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH4)) = q11EdgeS002G014082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 3 2 q11EdgeS002G014082P05LogH4 q11EdgeS002G014082P05LogH3 q11EdgeS002G014082P05LogH4_exact hBridge32
theorem q11EdgeS002G014082P05LogH2_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 2 4 = q11EdgeS002G014082P05LogH2 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH2 = N3.frac (126911384431518701216143319231543927287659755501241949101730443576185093289568) (631898777480014996624145570261316078547897890433708609171945266636744910956465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P05LogH3 = N3.frac (3198280531201281308337080536172524215014107040863295) (22285861067084991129642536761843538903562394091181093) := rfl
  have hInt19 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22285861067084991129642536761843538903562394091181093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126379755496002999324829114052263215709579578086741721834389053327348982191293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33244671962282237710009 : Int) * (3198280531201281308337080536172524215014107040863295 : Int) * (126379755496002999324829114052263215709579578086741721834389053327348982191293 : Int) = (106325787103140378262841035856142315616035482900045453468278049767222219655 : Int) * 5670849114403708108361401 * 22285861067084991129642536761843538903562394091181093 := rfl
  have hBridge23 : ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH3) = N3.frac (106325787103140378262841035856142315616035482900045453468278049767222219655) (126379755496002999324829114052263215709579578086741721834389053327348982191293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126379755496002999324829114052263215709579578086741721834389053327348982191293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631898777480014996624145570261316078547897890433708609171945266636744910956465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126379755496002999324829114052263215709579578086741721834389053327348982191293 + (106325787103140378262841035856142315616035482900045453468278049767222219655 : Int) * 5) * (631898777480014996624145570261316078547897890433708609171945266636744910956465 : Int) = (126911384431518701216143319231543927287659755501241949101730443576185093289568 : Int) * 5 * 126379755496002999324829114052263215709579578086741721834389053327348982191293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH3)) = N3.frac (126911384431518701216143319231543927287659755501241949101730443576185093289568) (631898777480014996624145570261316078547897890433708609171945266636744910956465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631898777480014996624145570261316078547897890433708609171945266636744910956465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631898777480014996624145570261316078547897890433708609171945266636744910956465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126911384431518701216143319231543927287659755501241949101730443576185093289568 : Int) * 631898777480014996624145570261316078547897890433708609171945266636744910956465 = (126911384431518701216143319231543927287659755501241949101730443576185093289568 : Int) * 631898777480014996624145570261316078547897890433708609171945266636744910956465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH3)) = q11EdgeS002G014082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 2 3 q11EdgeS002G014082P05LogH3 q11EdgeS002G014082P05LogH2 q11EdgeS002G014082P05LogH3_exact hBridge32
theorem q11EdgeS002G014082P05LogH1_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 1 5 = q11EdgeS002G014082P05LogH1 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH1 = N3.frac (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267) (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P05LogH2 = N3.frac (126911384431518701216143319231543927287659755501241949101730443576185093289568) (631898777480014996624145570261316078547897890433708609171945266636744910956465) := rfl
  have hInt19 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631898777480014996624145570261316078547897890433708609171945266636744910956465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33244671962282237710009 : Int) * (126911384431518701216143319231543927287659755501241949101730443576185093289568 : Int) * (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) = (4219127343704932253914998799143825959234084189983072977477948530908943716780197901950785705048886112 : Int) * 5670849114403708108361401 * 631898777480014996624145570261316078547897890433708609171945266636744910956465 := rfl
  have hBridge23 : ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH2) = N3.frac (4219127343704932253914998799143825959234084189983072977477948530908943716780197901950785705048886112) (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 + (4219127343704932253914998799143825959234084189983072977477948530908943716780197901950785705048886112 : Int) * 3) * (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) = (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267 : Int) * 3 * 3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH2)) = N3.frac (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267) (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267 : Int) * 3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 = (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267 : Int) * 3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH2)) = q11EdgeS002G014082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 1 4 q11EdgeS002G014082P05LogH2 q11EdgeS002G014082P05LogH1 q11EdgeS002G014082P05LogH2_exact hBridge32
theorem q11EdgeS002G014082P05LogH0_exact : hsum (q11EdgeS002G014082P05LogY ^ 2) 0 6 = q11EdgeS002G014082P05LogH0 := by
  have hBridge1 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt2 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge6 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge8 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P05LogH0 = N3.frac (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868) (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P05LogH1 = N3.frac (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267) (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465) := rfl
  have hInt19 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33244671962282237710009 : Int) * (1198686668232147884402277535566551868488914407998991965938934860696318554876215011372170520065981355267 : Int) * (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) = (39849945070938797459886172462880937548754491777200548064029408171982271160529211937352947560791680051874877085147848350767403 : Int) * 5670849114403708108361401 * 3583402622665328856445087610302224127589040971427026678884370736496228833478304440410659203082797407465 := rfl
  have hBridge23 : ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH1) = N3.frac (39849945070938797459886172462880937548754491777200548064029408171982271160529211937352947560791680051874877085147848350767403) (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 + (39849945070938797459886172462880937548754491777200548064029408171982271160529211937352947560791680051874877085147848350767403 : Int) * 1) * (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) = (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868 : Int) * 1 * 20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH1)) = N3.frac (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868) (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868 : Int) * 20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 = (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868 : Int) * 20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P05LogY ^ 2) * q11EdgeS002G014082P05LogH1)) = q11EdgeS002G014082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 0 5 q11EdgeS002G014082P05LogH1 q11EdgeS002G014082P05LogH0 q11EdgeS002G014082P05LogH1_exact hBridge32
theorem q11EdgeS002G014082P05LogP0_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P05LogP0 := by
  have hBridge1 : q11EdgeS002G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P05LogP1_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P05LogP1 := by
  have hBridge1 : q11EdgeS002G014082P05LogP1 = N3.frac (33244671962282237710009) (5670849114403708108361401) := rfl
  have hBridge2 : q11EdgeS002G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt4 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge8 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge10 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33244671962282237710009 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 1 * 5670849114403708108361401 := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogP0 * (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33244671962282237710009 : Int) * 5670849114403708108361401 = (33244671962282237710009 : Int) * 5670849114403708108361401 := rfl
  have hBridge19 : (q11EdgeS002G014082P05LogP0 * (q11EdgeS002G014082P05LogY ^ 2)) = q11EdgeS002G014082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 0 q11EdgeS002G014082P05LogP0 q11EdgeS002G014082P05LogP1 q11EdgeS002G014082P05LogP0_exact hBridge19
theorem q11EdgeS002G014082P05LogP2_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P05LogP2 := by
  have hBridge1 : q11EdgeS002G014082P05LogP2 = N3.frac (1105208213879754729613190236260267124378780081) (32158529678333320533394713942054168692009226682801) := rfl
  have hBridge2 : q11EdgeS002G014082P05LogP1 = N3.frac (33244671962282237710009) (5670849114403708108361401) := rfl
  have hBridge3 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt4 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge8 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge10 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge9.trans hBridge8
  have hInt11 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32158529678333320533394713942054168692009226682801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33244671962282237710009 : Int) * (33244671962282237710009 : Int) * (32158529678333320533394713942054168692009226682801 : Int) = (1105208213879754729613190236260267124378780081 : Int) * 5670849114403708108361401 * 5670849114403708108361401 := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogP1 * (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (1105208213879754729613190236260267124378780081) (32158529678333320533394713942054168692009226682801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32158529678333320533394713942054168692009226682801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32158529678333320533394713942054168692009226682801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1105208213879754729613190236260267124378780081 : Int) * 32158529678333320533394713942054168692009226682801 = (1105208213879754729613190236260267124378780081 : Int) * 32158529678333320533394713942054168692009226682801 := rfl
  have hBridge19 : (q11EdgeS002G014082P05LogP1 * (q11EdgeS002G014082P05LogY ^ 2)) = q11EdgeS002G014082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 1 q11EdgeS002G014082P05LogP1 q11EdgeS002G014082P05LogP2 q11EdgeS002G014082P05LogP1_exact hBridge19
theorem q11EdgeS002G014082P05LogP3_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P05LogP3 := by
  have hBridge1 : q11EdgeS002G014082P05LogP3 = N3.frac (36742284520452312734377075616946471995108572295884083388774463530729) (182366169546901874927603339180755001023924355103523408130431534382898964201) := rfl
  have hBridge2 : q11EdgeS002G014082P05LogP2 = N3.frac (1105208213879754729613190236260267124378780081) (32158529678333320533394713942054168692009226682801) := rfl
  have hBridge3 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt4 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge8 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge10 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge9.trans hBridge8
  have hInt11 : (32158529678333320533394713942054168692009226682801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182366169546901874927603339180755001023924355103523408130431534382898964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1105208213879754729613190236260267124378780081 : Int) * (33244671962282237710009 : Int) * (182366169546901874927603339180755001023924355103523408130431534382898964201 : Int) = (36742284520452312734377075616946471995108572295884083388774463530729 : Int) * 32158529678333320533394713942054168692009226682801 * 5670849114403708108361401 := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogP2 * (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (36742284520452312734377075616946471995108572295884083388774463530729) (182366169546901874927603339180755001023924355103523408130431534382898964201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182366169546901874927603339180755001023924355103523408130431534382898964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182366169546901874927603339180755001023924355103523408130431534382898964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36742284520452312734377075616946471995108572295884083388774463530729 : Int) * 182366169546901874927603339180755001023924355103523408130431534382898964201 = (36742284520452312734377075616946471995108572295884083388774463530729 : Int) * 182366169546901874927603339180755001023924355103523408130431534382898964201 := rfl
  have hBridge19 : (q11EdgeS002G014082P05LogP2 * (q11EdgeS002G014082P05LogY ^ 2)) = q11EdgeS002G014082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 2 q11EdgeS002G014082P05LogP2 q11EdgeS002G014082P05LogP3 q11EdgeS002G014082P05LogP2_exact hBridge19
theorem q11EdgeS002G014082P05LogP4_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P05LogP4 := by
  have hBridge1 : q11EdgeS002G014082P05LogP4 = N3.frac (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561) (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601) := rfl
  have hBridge2 : q11EdgeS002G014082P05LogP3 = N3.frac (36742284520452312734377075616946471995108572295884083388774463530729) (182366169546901874927603339180755001023924355103523408130431534382898964201) := rfl
  have hBridge3 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt4 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge8 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge10 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge9.trans hBridge8
  have hInt11 : (182366169546901874927603339180755001023924355103523408130431534382898964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36742284520452312734377075616946471995108572295884083388774463530729 : Int) * (33244671962282237710009 : Int) * (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 : Int) = (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561 : Int) * 182366169546901874927603339180755001023924355103523408130431534382898964201 * 5670849114403708108361401 := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogP3 * (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561) (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561 : Int) * 1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 = (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561 : Int) * 1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 := rfl
  have hBridge19 : (q11EdgeS002G014082P05LogP3 * (q11EdgeS002G014082P05LogY ^ 2)) = q11EdgeS002G014082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 3 q11EdgeS002G014082P05LogP3 q11EdgeS002G014082P05LogP4 q11EdgeS002G014082P05LogP3_exact hBridge19
theorem q11EdgeS002G014082P05LogP5_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P05LogP5 := by
  have hBridge1 : q11EdgeS002G014082P05LogP5 = N3.frac (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049) (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001) := rfl
  have hBridge2 : q11EdgeS002G014082P05LogP4 = N3.frac (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561) (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601) := rfl
  have hBridge3 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt4 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge8 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge10 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge9.trans hBridge8
  have hInt11 : (1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221485196027277674962152708769292724503837357679858647930976096553377612764188437762366561 : Int) * (33244671962282237710009 : Int) * (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 : Int) = (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049 : Int) * 1034171031072244980215032499365721248943446167800007699533728928281739923081761743264259510269205601 * 5670849114403708108361401 := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogP4 * (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049) (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049 : Int) * 5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 = (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049 : Int) * 5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 := rfl
  have hBridge19 : (q11EdgeS002G014082P05LogP4 * (q11EdgeS002G014082P05LogY ^ 2)) = q11EdgeS002G014082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 4 q11EdgeS002G014082P05LogP4 q11EdgeS002G014082P05LogP5 q11EdgeS002G014082P05LogP4_exact hBridge19
theorem q11EdgeS002G014082P05LogP6_exact : (q11EdgeS002G014082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P05LogP6 := by
  have hBridge1 : q11EdgeS002G014082P05LogP6 = N3.frac (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441) (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401) := rfl
  have hBridge2 : q11EdgeS002G014082P05LogP5 = N3.frac (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049) (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001) := rfl
  have hBridge3 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hInt4 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge8 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge10 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge9.trans hBridge8
  have hInt11 : (5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40607874648710861092539460883664545181151313637530309741558699102515131218847451649623941342440468240297076609049 : Int) * (33244671962282237710009 : Int) * (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 : Int) = (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441 : Int) * 5864627875698010146719700255584954518114054622544995668585826925315959155627314815054574164297866210603921729113514081407001 * 5670849114403708108361401 := rfl
  have hBridge15 : (q11EdgeS002G014082P05LogP5 * (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441) (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441 : Int) * 33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 = (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441 : Int) * 33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 := rfl
  have hBridge19 : (q11EdgeS002G014082P05LogP5 * (q11EdgeS002G014082P05LogY ^ 2)) = q11EdgeS002G014082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05LogY ^ 2) 5 q11EdgeS002G014082P05LogP5 q11EdgeS002G014082P05LogP6 q11EdgeS002G014082P05LogP5_exact hBridge19
def q11EdgeS002G014082P05LogPositive : QI := ⟨((930824375209 : Rat) / 1099511627776), ((930824375211 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P05LogPositive_exact : logPos q11EdgeS002G014082P05LogArgument q11EdgeS002G014082P05LogK = q11EdgeS002G014082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P05LogArgument q11EdgeS002G014082P05LogK q11EdgeS002G014082P05LogDown q11EdgeS002G014082P05LogUp q11EdgeS002G014082P05LogY q11EdgeS002G014082P05LogH0 q11EdgeS002G014082P05LogP6 q11EdgeS002G014082P05LogPositive
    q11EdgeS002G014082P05LogDown_exact q11EdgeS002G014082P05LogUp_exact q11EdgeS002G014082P05LogY_exact q11EdgeS002G014082P05LogH0_exact q11EdgeS002G014082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05LogDown = N3.frac (1281842842773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P05LogUp = N3.frac (640921421387) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082P05LogY = N3.frac (182331214997) (2381354470549) := rfl
  have hBridge7 : q11EdgeS002G014082P05LogH0 = N3.frac (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868) (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465) := rfl
  have hBridge8 : q11EdgeS002G014082P05LogP6 = N3.frac (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441) (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1281842842773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281842842772 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2381354470549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381354470548 rfl
  have hInt15 : (0 : Int) * 2381354470549 ≤ (182331214997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182331214997 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G014082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182331214997 : Int) * (20360785534364543955843647558064748342813953758895610539713919704391780745409175046101452426852898099794463668463474140426025868 : Int) * (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) = (3712406764774029195786784977426197671340310462784811866596157900495052460210885216067131309114483179526157116644919032139567491712591542396 : Int) * 2381354470549 * 20320935589293605158383761385601867405265199267118409991649890296219798474248645834164099479292106419742588791378326292075258465 := rfl
  have hBridge21 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0) = N3.frac (3712406764774029195786784977426197671340310462784811866596157900495052460210885216067131309114483179526157116644919032139567491712591542396) (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3712406764774029195786784977426197671340310462784811866596157900495052460210885216067131309114483179526157116644919032139567491712591542396 : Int) * (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) = (7424813529548058391573569954852395342680620925569623733192315800990104920421770432134262618228966359052314233289838064279134983425183084792 : Int) * 1 * 48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) = N3.frac (7424813529548058391573569954852395342680620925569623733192315800990104920421770432134262618228966359052314233289838064279134983425183084792) (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79197705308246619389801464478378763419008354700127917694298415875155502518403076561808378729018163424059905417405355969337806543400562084321754212664467185522149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182331214997 : Int) * (1349995471781869636757207981376483282271576200153144782021550636730365338364915715978883340364858485792867040334968466620133228727271441 : Int) * (79197705308246619389801464478378763419008354700127917694298415875155502518403076561808378729018163424059905417405355969337806543400562084321754212664467185522149 : Int) = (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * 2381354470549 * 33257419795209360798030007435331662042321348421049427980011006053260714351006695942710999533164764286583697816340171258992388698106645454198679568401 := rfl
  have hBridge31 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) = N3.frac (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677) (79197705308246619389801464478378763419008354700127917694298415875155502518403076561808378729018163424059905417405355969337806543400562084321754212664467185522149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2381354470549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182331214997 : Int) * (182331214997 : Int) * (5670849114403708108361401 : Int) = (33244671962282237710009 : Int) * 2381354470549 * 2381354470549 := rfl
  have hBridge36 : (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) = N3.frac (33244671962282237710009) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G014082P05LogY ^ 2) = (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogY) := pow_two q11EdgeS002G014082P05LogY
  have hBridge38 : (q11EdgeS002G014082P05LogY ^ 2) = N3.frac (33244671962282237710009) (5670849114403708108361401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5670849114403708108361401 - (33244671962282237710009 : Int) * 1) * (5670849114403708108361401 : Int) = (5637604442441425870651392 : Int) * 1 * 5670849114403708108361401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2)) = N3.frac (5637604442441425870651392) (5670849114403708108361401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79197705308246619389801464478378763419008354700127917694298415875155502518403076561808378729018163424059905417405355969337806543400562084321754212664467185522149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5670849114403708108361401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78733418271151821262800668231091419616065199541507731514152972019845680562551623830193699127253779841552166745520380426189521678639359113099209759183367420510208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5637604442441425870651392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * 5670849114403708108361401 * (78733418271151821262800668231091419616065199541507731514152972019845680562551623830193699127253779841552166745520380426189521678639359113099209759183367420510208 : Int) = (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * 79197705308246619389801464478378763419008354700127917694298415875155502518403076561808378729018163424059905417405355969337806543400562084321754212664467185522149 * (5637604442441425870651392 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))) = N3.frac (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677) (78733418271151821262800668231091419616065199541507731514152972019845680562551623830193699127253779841552166745520380426189521678639359113099209759183367420510208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78733418271151821262800668231091419616065199541507731514152972019845680562551623830193699127253779841552166745520380426189521678639359113099209759183367420510208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * (39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 : Int) = (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * 1 * 78733418271151821262800668231091419616065199541507731514152972019845680562551623830193699127253779841552166745520380426189521678639359113099209759183367420510208 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2)))) = N3.frac (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677) (39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G014082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G014082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G014082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G014082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((640921421387 : Int) * 1099511627776 - (1281842842773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G014082P05LogUp - q11EdgeS002G014082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281842842773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1281842842773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1281842842773 : Int) = (1 : Int) * 1099511627776 * (1281842842773 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G014082P05LogUp - q11EdgeS002G014082P05LogDown) / q11EdgeS002G014082P05LogDown) = N3.frac (1) (1281842842773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7424813529548058391573569954852395342680620925569623733192315800990104920421770432134262618228966359052314233289838064279134983425183084792 : Int) * 39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 - (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * 48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285) * (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) = (6976360289746271870592544923190752079537537043241035199873646156974912165075278611145354205733119627097008553184052015317538181046638502236156347145631869405689809 : Int) * 48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 * 39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) = N3.frac (6976360289746271870592544923190752079537537043241035199873646156974912165075278611145354205733119627097008553184052015317538181046638502236156347145631869405689809) (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G014082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6976360289746271870592544923190752079537537043241035199873646156974912165075278611145354205733119627097008553184052015317538181046638502236156347145631869405689809 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120) * (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 : Int) = (3670955359364278620555679260319437680827502770016236361185065979016184707105124387019777048299563052480101583044733598484893555627291391637316966871888079446720629899040915203329 : Int) * 45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogK : Rat) * L2.lo)) = N3.frac (3670955359364278620555679260319437680827502770016236361185065979016184707105124387019777048299563052480101583044733598484893555627291391637316966871888079446720629899040915203329) (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7424813529548058391573569954852395342680620925569623733192315800990104920421770432134262618228966359052314233289838064279134983425183084792 : Int) * 39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 + (246146314610436519426204782341799945339634998692191345576440049433006487627770099851929966644046540996579110340350206384530929655855905786149000677 : Int) * 48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285) * (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) = (6976360289746840468579295031550626612584746601114769756720625118983193741589468856131774354663777585319956300693754113062424390023386768683661374287997873597253679 : Int) * 48391350811302604424854417382969085586571009015683744050556136017328430971775862010996063571493020672501076492159356023218643456382405447285 * 39366709135575910631400334115545709808032599770753865757076486009922840281275811915096849563626889920776083372760190213094760839319679556549604879591683710255104 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) = N3.frac (6976360289746840468579295031550626612584746601114769756720625118983193741589468856131774354663777585319956300693754113062424390023386768683661374287997873597253679) (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281842842773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6976360289746840468579295031550626612584746601114769756720625118983193741589468856131774354663777585319956300693754113062424390023386768683661374287997873597253679 : Int) * 1281842842773 + (1 : Int) * 45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120) * (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) = (6976360289782311703846504888090679879737128233963554389979988588939626496756453952718828575699201480432370078900584030939095337784904795828646433934445033403779119 : Int) * 45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 * 1281842842773 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogUp - q11EdgeS002G014082P05LogDown) / q11EdgeS002G014082P05LogDown)) = N3.frac (6976360289782311703846504888090679879737128233963554389979988588939626496756453952718828575699201480432370078900584030939095337784904795828646433934445033403779119) (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G014082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6976360289782311703846504888090679879737128233963554389979988588939626496756453952718828575699201480432370078900584030939095337784904795828646433934445033403779119 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120) * (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 : Int) = (3670955359367715646894202029670588000592484857783453471335843803866260910130045678649085295912607354094605289687124905693913553513358239752152184877853063757433835583314481896191 : Int) * 45468549051590176779267385903455294828277652735220714949423341341460880524873562761936861245989057858496376295538019696124448769414229887814793635928394685344645120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogUp - q11EdgeS002G014082P05LogDown) / q11EdgeS002G014082P05LogDown)) + ((q11EdgeS002G014082P05LogK : Rat) * L2.hi)) = N3.frac (3670955359367715646894202029670588000592484857783453471335843803866260910130045678649085295912607354094605289687124905693913553513358239752152184877853063757433835583314481896191) (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930824375209 : Int) * 4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 ≤ (3670955359364278620555679260319437680827502770016236361185065979016184707105124387019777048299563052480101583044733598484893555627291391637316966871888079446720629899040915203329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2110642527544377347290162930717948453921674177001212742163442989204058450638917004193522571984603850479692147281122159888597663066977700768594942334702156006531216437054804066304 rfl
  have hInt114 : (3670955359364278620555679260319437680827502770016236361185065979016184707105124387019777048299563052480101583044733598484893555627291391637316966871888079446720629899040915203329 : Int) * 1099511627776 < ((930824375209 : Int)+1) * 4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225576215931553513159378724198366131599799968432281344047126520441487558889582862476786613614633387307208973432876605687235540192893771381711152400290318105468783562945195933695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogK : Rat) * L2.lo))) = N3.frac (930824375209) 1099511627776 := root129_rdn_cert (930824375209 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930824375211 : Int)-1) * 4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 < (3670955359367715646894202029670588000592484857783453471335843803866260910130045678649085295912607354094605289687124905693913553513358239752152184877853063757433835583314481896191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553474208246601831363312698659994952815982183048137649384782625131176894731531659403620025349441953454040741109184739758203620899333752368673624730287819309256454995049464201215 rfl
  have hInt118 : (3670955359367715646894202029670588000592484857783453471335843803866260910130045678649085295912607354094605289687124905693913553513358239752152184877853063757433835583314481896191 : Int) * 1099511627776 ≤ (930824375211 : Int) * 4336218743475930860449541654916314585521474145433494086210569509645546009528499866670309185599237237786901120713998765575833203259871472150306094734992474112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2782744535229329029086228956256319632705491962385356436825786884514369114796968207266689160249795284332860379604814025817629582360537719781632470004704654802743545004950535798784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogUp - q11EdgeS002G014082P05LogDown) / q11EdgeS002G014082P05LogDown)) + ((q11EdgeS002G014082P05LogK : Rat) * L2.hi))) = N3.frac (930824375211) 1099511627776 := root129_rup_cert (930824375211 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G014082P05LogPositive.lo = N3.frac (930824375209) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G014082P05LogPositive.hi = N3.frac (930824375211) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930824375209 : Int) * 1099511627776 = (930824375209 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogK : Rat) * L2.lo))) = q11EdgeS002G014082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930824375211 : Int) * 1099511627776 = (930824375211 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P05LogY * q11EdgeS002G014082P05LogP6) / ((1 : Rat) - (q11EdgeS002G014082P05LogY ^ 2))))) + ((q11EdgeS002G014082P05LogUp - q11EdgeS002G014082P05LogDown) / q11EdgeS002G014082P05LogDown)) + ((q11EdgeS002G014082P05LogK : Rat) * L2.hi))) = q11EdgeS002G014082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G014082P05LogValue : QI := ⟨((930824375209 : Rat) / 1099511627776), ((930824375211 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P05LogValue_exact : logI q11EdgeS002G014082P05LogArgument = q11EdgeS002G014082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P05LogArgument q11EdgeS002G014082P05LogK q11EdgeS002G014082P05LogPositive q11EdgeS002G014082P05LogValue q11EdgeS002G014082P05LogK_exact q11EdgeS002G014082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05LogArgument = N3.frac (3595440441210735397633787039913188046329) (1542009847140638784392335330621506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1542009847140638784392335330621506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542009847140638784392335330621506249999 rfl
  have hInt7 : (0 : Int) * 1542009847140638784392335330621506250000 < (3595440441210735397633787039913188046329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3595440441210735397633787039913188046328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P05LogPositive.lo = N3.frac (930824375209) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P05LogPositive.hi = N3.frac (930824375211) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082P05LogValue.lo = N3.frac (930824375209) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P05LogValue.hi = N3.frac (930824375211) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (930824375209 : Int) * 1099511627776 = (930824375209 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P05LogPositive.lo = q11EdgeS002G014082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (930824375211 : Int) * 1099511627776 = (930824375211 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082P05LogPositive.hi = q11EdgeS002G014082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P05AtanMagnitude : Rat := ((59609189768246683573 : Rat) / 6494993178125000000)
def q11EdgeS002G014082P05AtanReduced : Rat := ((6494993178125000000 : Rat) / 59609189768246683573)
def q11EdgeS002G014082P05AtanRatio : Rat := ((6494993178125000000 : Rat) / 59609189768246683573)
def q11EdgeS002G014082P05AtanDown : Rat := ((59901170855 : Rat) / 549755813888)
def q11EdgeS002G014082P05AtanUp : Rat := ((119802341711 : Rat) / 1099511627776)
def q11EdgeS002G014082P05AtanIndex : Nat := 0
theorem q11EdgeS002G014082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P05AtanArgument = q11EdgeS002G014082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P05AtanArgument = N3.frac (59609189768246683573) (6494993178125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt5 : (0 : Int) * 6494993178125000000 ≤ (59609189768246683573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59609189768246683573 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P05AtanMagnitude = N3.frac (59609189768246683573) (6494993178125000000) := rfl
  have hInt8 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59609189768246683573 : Int) * 6494993178125000000 = (59609189768246683573 : Int) * 6494993178125000000 := rfl
  have hBridge11 : q11EdgeS002G014082P05AtanArgument = q11EdgeS002G014082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P05AtanMagnitude = q11EdgeS002G014082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P05AtanMagnitude = N3.frac (59609189768246683573) (6494993178125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt5 : (1 : Int) * 6494993178125000000 < (59609189768246683573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53114196590121683572 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6494993178125000000 * (59609189768246683573 : Int) = (6494993178125000000 : Int) * 1 * (59609189768246683573 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P05AtanMagnitude) = N3.frac (6494993178125000000) (59609189768246683573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P05AtanReduced = N3.frac (6494993178125000000) (59609189768246683573) := rfl
  have hInt14 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6494993178125000000 : Int) * 59609189768246683573 = (6494993178125000000 : Int) * 59609189768246683573 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P05AtanMagnitude) = q11EdgeS002G014082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P05AtanIndex_exact : atIdx q11EdgeS002G014082P05AtanReduced = q11EdgeS002G014082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P05AtanReduced = N3.frac (6494993178125000000) (59609189768246683573) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59609189768246683573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59609189768246683572 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6494993178125000000 : Int) * 8 < (1 : Int) * 59609189768246683573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7649244343246683572 rfl
  have hBridge13 : q11EdgeS002G014082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P05AtanIndex]
theorem q11EdgeS002G014082P05AtanRatio_exact : (q11EdgeS002G014082P05AtanReduced - (q11EdgeS002G014082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P05AtanReduced * ((q11EdgeS002G014082P05AtanIndex : Rat) / 4)) = q11EdgeS002G014082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P05AtanReduced = N3.frac (6494993178125000000) (59609189768246683573) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6494993178125000000 : Int) * 1 - (0 : Int) * 59609189768246683573) * (59609189768246683573 : Int) = (6494993178125000000 : Int) * 59609189768246683573 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P05AtanReduced - ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6494993178125000000) (59609189768246683573) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6494993178125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59609189768246683573 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P05AtanReduced * ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P05AtanReduced * ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6494993178125000000 : Int) * 1 * (59609189768246683573 : Int) = (6494993178125000000 : Int) * 59609189768246683573 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P05AtanReduced - ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P05AtanReduced * ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6494993178125000000) (59609189768246683573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P05AtanRatio = N3.frac (6494993178125000000) (59609189768246683573) := rfl
  have hInt35 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59609189768246683573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6494993178125000000 : Int) * 59609189768246683573 = (6494993178125000000 : Int) * 59609189768246683573 := rfl
  have hBridge38 : ((q11EdgeS002G014082P05AtanReduced - ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P05AtanReduced * ((q11EdgeS002G014082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P05AtanDown_exact : rdn q11EdgeS002G014082P05AtanRatio = q11EdgeS002G014082P05AtanDown := by
  have hBridge1 : q11EdgeS002G014082P05AtanRatio = N3.frac (6494993178125000000) (59609189768246683573) := rfl
  have hInt2 : 0 < (59609189768246683573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119802341710 : Int) * 59609189768246683573 ≤ (6494993178125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2509372613210270170 rfl
  have hInt4 : (6494993178125000000 : Int) * 1099511627776 < ((119802341710 : Int)+1) * 59609189768246683573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57099817155036413402 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P05AtanRatio) = N3.frac (119802341710) 1099511627776 := root129_rdn_cert (119802341710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119802341710 : Int) * 549755813888 = (59901170855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P05AtanRatio) = q11EdgeS002G014082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P05AtanUp_exact : rup q11EdgeS002G014082P05AtanRatio = q11EdgeS002G014082P05AtanUp := by
  have hBridge1 : q11EdgeS002G014082P05AtanRatio = N3.frac (6494993178125000000) (59609189768246683573) := rfl
  have hInt2 : 0 < (59609189768246683573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119802341711 : Int)-1) * 59609189768246683573 < (6494993178125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2509372613210270169 rfl
  have hInt4 : (6494993178125000000 : Int) * 1099511627776 ≤ (119802341711 : Int) * 59609189768246683573 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57099817155036413403 rfl
  have hBridge5 : (rup q11EdgeS002G014082P05AtanRatio) = N3.frac (119802341711) 1099511627776 := root129_rup_cert (119802341711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P05AtanUp = N3.frac (119802341711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119802341711 : Int) * 1099511627776 = (119802341711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P05AtanRatio) = q11EdgeS002G014082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P05AtanH0 : Rat := ((1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G014082P05AtanH1 : Rat := ((1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G014082P05AtanH2 : Rat := ((18970885467330160654264173437486423118242642323571827205208178824775623637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G014082P05AtanH3 : Rat := ((8960349700306555459156083341873776520580652223839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G014082P05AtanH4 : Rat := ((3292252651512031117562759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G014082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P05AtanP1 : Rat := ((3588150269799901431025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G014082P05AtanP2 : Rat := ((12874822358665105431451519690805842832550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G014082P05AtanP3 : Rat := ((46196797319870001363665015082374352429974806267056609388258140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G014082P05AtanP4 : Rat := ((165761050767182908723000889451474936833434357533856592452422092889385714643043187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G014082P05AtanP5 : Rat := ((594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G014082P05AtanP6 : Rat := ((2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G014082P05AtanH6_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 6 0 = q11EdgeS002G014082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P05AtanH5_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 5 1 = q11EdgeS002G014082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3588150269799901431025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH6)) = q11EdgeS002G014082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P05AtanDown ^ 2) 5 0 q11EdgeS002G014082P05AtanH6 q11EdgeS002G014082P05AtanH5 q11EdgeS002G014082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7359eff9b79ce0c9 : q11EdgeS002G014082P05AtanH4 = N3.frac (3292252651512031117562759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanH4_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 4 2 = q11EdgeS002G014082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH4 = N3.frac (3292252651512031117562759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7359eff9b79ce0c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3588150269799901431025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3588150269799901431025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH5) = N3.frac (-3588150269799901431025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3588150269799901431025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292252651512031117562759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH5)) = N3.frac (3292252651512031117562759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292252651512031117562759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292252651512031117562759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH5)) = q11EdgeS002G014082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P05AtanDown ^ 2) 4 1 q11EdgeS002G014082P05AtanH5 q11EdgeS002G014082P05AtanH4 q11EdgeS002G014082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95618673b052f157 : q11EdgeS002G014082P05AtanH3 = N3.frac (8960349700306555459156083341873776520580652223839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanH3_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 3 3 = q11EdgeS002G014082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH3 = N3.frac (8960349700306555459156083341873776520580652223839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95618673b052f157
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P05AtanH4 = N3.frac (3292252651512031117562759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7359eff9b79ce0c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3588150269799901431025 : Int) * (3292252651512031117562759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11813097239772335318459508651174951934347197975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH4) = N3.frac (-11813097239772335318459508651174951934347197975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11813097239772335318459508651174951934347197975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8960349700306555459156083341873776520580652223839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH4)) = N3.frac (8960349700306555459156083341873776520580652223839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8960349700306555459156083341873776520580652223839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8960349700306555459156083341873776520580652223839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH4)) = q11EdgeS002G014082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P05AtanDown ^ 2) 3 2 q11EdgeS002G014082P05AtanH4 q11EdgeS002G014082P05AtanH3 q11EdgeS002G014082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b6b7a6d913123ef : q11EdgeS002G014082P05AtanH2 = N3.frac (18970885467330160654264173437486423118242642323571827205208178824775623637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanH2_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 2 4 = q11EdgeS002G014082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH2 = N3.frac (18970885467330160654264173437486423118242642323571827205208178824775623637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2b6b7a6d913123ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P05AtanH3 = N3.frac (8960349700306555459156083341873776520580652223839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95618673b052f157
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3588150269799901431025 : Int) * (8960349700306555459156083341873776520580652223839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-32151081194656432900993962549098287190366349456896865140467664719204975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH3) = N3.frac (-32151081194656432900993962549098287190366349456896865140467664719204975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-32151081194656432900993962549098287190366349456896865140467664719204975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18970885467330160654264173437486423118242642323571827205208178824775623637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH3)) = N3.frac (18970885467330160654264173437486423118242642323571827205208178824775623637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18970885467330160654264173437486423118242642323571827205208178824775623637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18970885467330160654264173437486423118242642323571827205208178824775623637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH3)) = q11EdgeS002G014082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P05AtanDown ^ 2) 2 3 q11EdgeS002G014082P05AtanH3 q11EdgeS002G014082P05AtanH2 q11EdgeS002G014082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_afa085f6e57dac75 : q11EdgeS002G014082P05AtanH1 = N3.frac (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanH1_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 1 5 = q11EdgeS002G014082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH1 = N3.frac (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afa085f6e57dac75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P05AtanH2 = N3.frac (18970885467330160654264173437486423118242642323571827205208178824775623637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2b6b7a6d913123ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3588150269799901431025 : Int) * (18970885467330160654264173437486423118242642323571827205208178824775623637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-13614077561588749019307996262053725279320867818377193840998316144387761278543286484954623027585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH2) = N3.frac (-13614077561588749019307996262053725279320867818377193840998316144387761278543286484954623027585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-13614077561588749019307996262053725279320867818377193840998316144387761278543286484954623027585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH2)) = N3.frac (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH2)) = q11EdgeS002G014082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P05AtanDown ^ 2) 1 4 q11EdgeS002G014082P05AtanH2 q11EdgeS002G014082P05AtanH1 q11EdgeS002G014082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c42feacd156b65b : q11EdgeS002G014082P05AtanH0 = N3.frac (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanH0_exact : hsum (-q11EdgeS002G014082P05AtanDown ^ 2) 0 6 = q11EdgeS002G014082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge8 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (-3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P05AtanH0 = N3.frac (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c42feacd156b65b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P05AtanH1 = N3.frac (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afa085f6e57dac75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3588150269799901431025 : Int) * (1913780474382669958141824871414378065631713291026883704040902509663943319406331584824827572606591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-6866931925493960559371208705494313631213429330588166881000997293662023813741283749430014660673992277099868230246885775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH1) = N3.frac (-6866931925493960559371208705494313631213429330588166881000997293662023813741283749430014660673992277099868230246885775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-6866931925493960559371208705494313631213429330588166881000997293662023813741283749430014660673992277099868230246885775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH1)) = N3.frac (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P05AtanDown ^ 2)) * q11EdgeS002G014082P05AtanH1)) = q11EdgeS002G014082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P05AtanDown ^ 2) 0 5 q11EdgeS002G014082P05AtanH1 q11EdgeS002G014082P05AtanH0 q11EdgeS002G014082P05AtanH1_exact hBridge33
theorem q11EdgeS002G014082P05AtanP0_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb948943851d55b3 : q11EdgeS002G014082P05AtanP1 = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanP1_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP1 = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eb948943851d55b3
  have hBridge2 : q11EdgeS002G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge10 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3588150269799901431025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05AtanP0 * (q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3588150269799901431025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3588150269799901431025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P05AtanP0 * (q11EdgeS002G014082P05AtanDown ^ 2)) = q11EdgeS002G014082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05AtanDown ^ 2) 0 q11EdgeS002G014082P05AtanP0 q11EdgeS002G014082P05AtanP1 q11EdgeS002G014082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aeb52b2ea4197b03 : q11EdgeS002G014082P05AtanP2 = N3.frac (12874822358665105431451519690805842832550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanP2_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP2 = N3.frac (12874822358665105431451519690805842832550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aeb52b2ea4197b03
  have hBridge2 : q11EdgeS002G014082P05AtanP1 = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eb948943851d55b3
  have hBridge3 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge10 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3588150269799901431025 : Int) * (3588150269799901431025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12874822358665105431451519690805842832550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05AtanP1 * (q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (12874822358665105431451519690805842832550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12874822358665105431451519690805842832550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12874822358665105431451519690805842832550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P05AtanP1 * (q11EdgeS002G014082P05AtanDown ^ 2)) = q11EdgeS002G014082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05AtanDown ^ 2) 1 q11EdgeS002G014082P05AtanP1 q11EdgeS002G014082P05AtanP2 q11EdgeS002G014082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_defea7bf877b32bb : q11EdgeS002G014082P05AtanP3 = N3.frac (46196797319870001363665015082374352429974806267056609388258140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanP3_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP3 = N3.frac (46196797319870001363665015082374352429974806267056609388258140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_defea7bf877b32bb
  have hBridge2 : q11EdgeS002G014082P05AtanP2 = N3.frac (12874822358665105431451519690805842832550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aeb52b2ea4197b03
  have hBridge3 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge10 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12874822358665105431451519690805842832550625 : Int) * (3588150269799901431025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (46196797319870001363665015082374352429974806267056609388258140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05AtanP2 * (q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (46196797319870001363665015082374352429974806267056609388258140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46196797319870001363665015082374352429974806267056609388258140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (46196797319870001363665015082374352429974806267056609388258140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P05AtanP2 * (q11EdgeS002G014082P05AtanDown ^ 2)) = q11EdgeS002G014082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05AtanDown ^ 2) 2 q11EdgeS002G014082P05AtanP2 q11EdgeS002G014082P05AtanP3 q11EdgeS002G014082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e750fae4bad95e32 : q11EdgeS002G014082P05AtanP4 = N3.frac (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanP4_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP4 = N3.frac (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e750fae4bad95e32
  have hBridge2 : q11EdgeS002G014082P05AtanP3 = N3.frac (46196797319870001363665015082374352429974806267056609388258140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_defea7bf877b32bb
  have hBridge3 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge10 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46196797319870001363665015082374352429974806267056609388258140625 : Int) * (3588150269799901431025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05AtanP3 * (q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P05AtanP3 * (q11EdgeS002G014082P05AtanDown ^ 2)) = q11EdgeS002G014082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05AtanDown ^ 2) 3 q11EdgeS002G014082P05AtanP3 q11EdgeS002G014082P05AtanP4 q11EdgeS002G014082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1018b78476d13b3 : q11EdgeS002G014082P05AtanP5 = N3.frac (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanP5_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP5 = N3.frac (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1018b78476d13b3
  have hBridge2 : q11EdgeS002G014082P05AtanP4 = N3.frac (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e750fae4bad95e32
  have hBridge3 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge10 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165761050767182908723000889451474936833434357533856592452422092889385714643043187890625 : Int) * (3588150269799901431025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05AtanP4 * (q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P05AtanP4 * (q11EdgeS002G014082P05AtanDown ^ 2)) = q11EdgeS002G014082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05AtanDown ^ 2) 4 q11EdgeS002G014082P05AtanP4 q11EdgeS002G014082P05AtanP5 q11EdgeS002G014082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0850a9f7690621f0 : q11EdgeS002G014082P05AtanP6 = N3.frac (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanP6_exact : (q11EdgeS002G014082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P05AtanP6 = N3.frac (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0850a9f7690621f0
  have hBridge2 : q11EdgeS002G014082P05AtanP5 = N3.frac (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1018b78476d13b3
  have hBridge3 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59901170855 : Int) * (59901170855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3588150269799901431025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P05AtanDown ^ 2) = (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanDown) := pow_two q11EdgeS002G014082P05AtanDown
  have hBridge10 : (q11EdgeS002G014082P05AtanDown ^ 2) = N3.frac (3588150269799901431025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (594775559032582512023515370767999423850228127448935333472315080492414985570737763784526179382713888681640625 : Int) * (3588150269799901431025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P05AtanP5 * (q11EdgeS002G014082P05AtanDown ^ 2)) = N3.frac (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P05AtanP5 * (q11EdgeS002G014082P05AtanDown ^ 2)) = q11EdgeS002G014082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P05AtanDown ^ 2) 5 q11EdgeS002G014082P05AtanP5 q11EdgeS002G014082P05AtanP6 q11EdgeS002G014082P05AtanP5_exact hBridge19
def q11EdgeS002G014082P05AtanSeries : QI := ⟨((409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Rat) / (9009 * 2 ^ 507)), ((409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G014082P05AtanShifted : QI := ⟨((409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Rat) / (9009 * 2 ^ 507)), ((409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G014082P05AtanPositive : QI := ⟨((526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G014082P05AtanValue : QI := ⟨((1607777241163 : Rat) / 1099511627776), ((1607777241165 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6d692161544a7a83 : q11EdgeS002G014082P05AtanSeries.lo = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e50c0f6ca782c35b : q11EdgeS002G014082P05AtanSeries.hi = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanSeries_exact : atser q11EdgeS002G014082P05AtanRatio = q11EdgeS002G014082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P05AtanRatio q11EdgeS002G014082P05AtanDown q11EdgeS002G014082P05AtanUp q11EdgeS002G014082P05AtanH0 q11EdgeS002G014082P05AtanP6 q11EdgeS002G014082P05AtanSeries
    q11EdgeS002G014082P05AtanDown_exact q11EdgeS002G014082P05AtanUp_exact q11EdgeS002G014082P05AtanH0_exact q11EdgeS002G014082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05AtanDown = N3.frac (59901170855) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G014082P05AtanUp = N3.frac (119802341711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P05AtanH0 = N3.frac (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c42feacd156b65b
  have hBridge7 : q11EdgeS002G014082P05AtanP6 = N3.frac (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0850a9f7690621f0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (59901170855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59901170855 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (59901170855 : Int) * (1740690846896993981463628777816075245851683166793095323735841711771444228195703001288015522275981786223955696395841017457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (104269419825711483069559530388255557067297803363400665421402191264056945423254413856989702863745643439469255463757780498108794615735 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanH0) = N3.frac (104269419825711483069559530388255557067297803363400665421402191264056945423254413856989702863745643439469255463757780498108794615735) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59901170855 : Int) * (2134144082613148141090729527915831082808447263631436594981401515978805898040844634268093932205878004262873554659665011582275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) = N3.frac (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) / (13 : Rat)) = N3.frac (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((104269419825711483069559530388255557067297803363400665421402191264056945423254413856989702863745643439469255463757780498108794615735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanH0) - ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) / (13 : Rat))) = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((104269419825711483069559530388255557067297803363400665421402191264056945423254413856989702863745643439469255463757780498108794615735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (127837729321797421668901435508279689750628452776043911225080367756002464657426344205803082508253085368636807130929775235855432063489990234375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (409675479926593979538377358158467540615775722367077093316999842910555478612189590175412838420136244107040530089528004730995528058013406633777560011449079795 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanH0) + ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) / (13 : Rat))) = N3.frac (409675479926593979538377358158467540615775722367077093316999842910555478612189590175412838420136244107040530089528004730995528058013406633777560011449079795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((119802341711 : Int) * 549755813888 - (59901170855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G014082P05AtanUp - q11EdgeS002G014082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((409675479926593979538377358158467540615775722367077093316999842910555478612189590175412838420136244107040530089528004730995528058013406633777560011449079795 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanH0) + ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P05AtanUp - q11EdgeS002G014082P05AtanDown)) = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P05AtanSeries.lo = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d692161544a7a83
  have hBridge52 : q11EdgeS002G014082P05AtanSeries.hi = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e50c0f6ca782c35b
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanH0) - ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) / (13 : Rat))) = q11EdgeS002G014082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanH0) + ((q11EdgeS002G014082P05AtanDown * q11EdgeS002G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P05AtanUp - q11EdgeS002G014082P05AtanDown)) = q11EdgeS002G014082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9fcc7b15a1e9a185 : q11EdgeS002G014082P05AtanShifted.lo = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f052d1b6c6115c5f : q11EdgeS002G014082P05AtanShifted.hi = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanShifted_exact : atanS q11EdgeS002G014082P05AtanReduced = q11EdgeS002G014082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P05AtanReduced q11EdgeS002G014082P05AtanRatio q11EdgeS002G014082P05AtanIndex q11EdgeS002G014082P05AtanSeries q11EdgeS002G014082P05AtanShifted
    q11EdgeS002G014082P05AtanIndex_exact q11EdgeS002G014082P05AtanRatio_exact q11EdgeS002G014082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05AtanSeries.lo = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d692161544a7a83
  have hBridge5 : q11EdgeS002G014082P05AtanSeries.hi = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e50c0f6ca782c35b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P05AtanSeries.lo) = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P05AtanSeries.hi) = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P05AtanShifted.lo = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fcc7b15a1e9a185
  have hBridge17 : q11EdgeS002G014082P05AtanShifted.hi = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f052d1b6c6115c5f
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P05AtanSeries.lo) = q11EdgeS002G014082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P05AtanSeries.hi) = q11EdgeS002G014082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b31b57581d0464e1 : q11EdgeS002G014082P05AtanPositive.lo = N3.frac (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8c14f44c55b2a85 : q11EdgeS002G014082P05AtanPositive.hi = N3.frac (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P05AtanPositive_exact : atanP q11EdgeS002G014082P05AtanMagnitude = q11EdgeS002G014082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P05AtanMagnitude q11EdgeS002G014082P05AtanReduced q11EdgeS002G014082P05AtanShifted q11EdgeS002G014082P05AtanPositive
    q11EdgeS002G014082P05AtanReduced_exact q11EdgeS002G014082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05AtanMagnitude = N3.frac (59609189768246683573) (6494993178125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt7 : (1 : Int) * 6494993178125000000 < (59609189768246683573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53114196590121683572 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P05AtanShifted.lo = N3.frac (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fcc7b15a1e9a185
  have hBridge24 : q11EdgeS002G014082P05AtanShifted.hi = N3.frac (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f052d1b6c6115c5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (409675479930027064583518565923667346456010907333933675429703544704755935771523693446290190528493646167892458698924840768895033949818227289648496066420316147 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P05AtanShifted.hi) = N3.frac (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (409675479926416796445537346932034443226161246717082722281452246049597517222479770759397645507067001034684091313207074116312059389536511004937562884984236045 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P05AtanShifted.lo) = N3.frac (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P05AtanPositive.lo = N3.frac (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b31b57581d0464e1
  have hBridge46 : q11EdgeS002G014082P05AtanPositive.hi = N3.frac (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8c14f44c55b2a85
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P05AtanShifted.hi) = q11EdgeS002G014082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P05AtanShifted.lo) = q11EdgeS002G014082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P05AtanValue_exact : atanI q11EdgeS002G014082P05AtanArgument = q11EdgeS002G014082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P05AtanArgument q11EdgeS002G014082P05AtanMagnitude q11EdgeS002G014082P05AtanPositive q11EdgeS002G014082P05AtanValue
    q11EdgeS002G014082P05AtanMagnitude_exact q11EdgeS002G014082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05AtanArgument = N3.frac (59609189768246683573) (6494993178125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt7 : (0 : Int) * 6494993178125000000 ≤ (59609189768246683573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59609189768246683573 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P05AtanPositive.lo = N3.frac (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b31b57581d0464e1
  have hBridge10 : q11EdgeS002G014082P05AtanPositive.hi = N3.frac (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8c14f44c55b2a85
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1607777241163 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81349678551519936726311048025128208413010727010778574579573422087080436889824641280176632503544188124765537782214976885584002131299005610459364351765585742201263275114496 rfl
  have hInt13 : (526393509154878630589443340569484201289932622245086624468762276737540631837821953737403195579784156399984055400517039432537426491534537232834822612772475200055326409476221 : Int) * 1099511627776 < ((1607777241163 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 278635379877878770633904112847916722767650017530261106675980434543511230246524395157120489832443001227924136745436252114929160273753258867292548551709614257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P05AtanPositive.lo) = N3.frac (1607777241163) 1099511627776 := root129_rdn_cert (1607777241163 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1607777241165 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99928674406339485746875414379069267895437175127985230994872184168227879008261206936969562841775176443724562549743060155694166823757711974921676163204927210190240871350271 rfl
  have hInt17 : (526393509155222932591096516269005853719350891330325238668985810816000531720105651316348976278501737337824720335938675232490626924136183373861609194816893941839532751337347 : Int) * 1099511627776 ≤ (1607777241165 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260056384023059221613339746493975663285223569413054450260681672462363788128087829500327559494212012908965111977908168844818995581294552502830236740270272789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G014082P05AtanPositive.hi) = N3.frac (1607777241165) 1099511627776 := root129_rup_cert (1607777241165 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P05AtanValue.lo = N3.frac (1607777241163) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082P05AtanValue.hi = N3.frac (1607777241165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607777241163 : Int) * 1099511627776 = (1607777241163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P05AtanPositive.lo) = q11EdgeS002G014082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607777241165 : Int) * 1099511627776 = (1607777241165 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P05AtanPositive.hi) = q11EdgeS002G014082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P05 : EV := ⟨⟨((-348316057051 : Rat) / 549755813888), ((-696632114099 : Rat) / 1099511627776)⟩, ⟨((930824375209 : Rat) / 2199023255552), ((930824375211 : Rat) / 2199023255552)⟩, ⟨((1607777241163 : Rat) / 1099511627776), ((1607777241165 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082P05AtU_exact : edge q11EdgeS002G014082P05U q11EdgeS002G014082Y = q11EdgeS002G014082P05 := by
  refine q11Edge082_exact q11EdgeS002G014082P05U q11EdgeS002G014082Y q11EdgeS002G014082P05LogArgument q11EdgeS002G014082P05AtanArgument q11EdgeS002G014082P05LogValue q11EdgeS002G014082P05AtanValue q11EdgeS002G014082P05
    q11EdgeS002G014082P05LogArgument_exact q11EdgeS002G014082P05AtanArgument_exact q11EdgeS002G014082P05LogValue_exact q11EdgeS002G014082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P05U = N3.frac (59609189768246683573) (39268433214741822500) := rfl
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
  have hInt17 : 0 < (39268433214741822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39268433214741822499 rfl
  have hInt18 : (0 : Int) * 39268433214741822500 ≤ (59609189768246683573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59609189768246683573 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P05LogValue.lo = N3.frac (930824375209) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P05LogValue.hi = N3.frac (930824375211) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (930824375209 : Int) * (2199023255552 : Int) = (930824375209 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) = N3.frac (930824375209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (930824375211 : Int) * (2199023255552 : Int) = (930824375211 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) = N3.frac (930824375211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P05AtanValue.lo = N3.frac (1607777241163) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082P05AtanValue.hi = N3.frac (1607777241165) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((930824375209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268198880343 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1268198880343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59609189768246683573 : Int) * (-1268198880343 : Int) * (86352197848307851633119723520000 : Int) = (-75596307722243855761501610705539 : Int) * 39268433214741822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75596307722243855761501610705539) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1607777241163 : Int) * (1079402473103848145413996544 : Int) = (261062555332457948528984375 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.lo) = N3.frac (261062555332457948528984375) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75596307722243855761501610705539 : Int) * 1079402473103848145413996544 + (261062555332457948528984375 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-54711303295647219879182860705539 : Int) * 86352197848307851633119723520000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.lo)) = N3.frac (-54711303295647219879182860705539) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((930824375211 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268198880341 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1268198880341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59609189768246683573 : Int) * (-1268198880341 : Int) * (86352197848307851633119723520000 : Int) = (-75596307722124637381965117338393 : Int) * 39268433214741822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75596307722124637381965117338393) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1607777241165 : Int) * (1079402473103848145413996544 : Int) = (261062555332782698187890625 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.hi) = N3.frac (261062555332782698187890625) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75596307722124637381965117338393 : Int) * 1079402473103848145413996544 + (261062555332782698187890625 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-54711303295502021526933867338393 : Int) * 86352197848307851633119723520000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.hi)) = N3.frac (-54711303295502021526933867338393) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-696632114102 : Int) * 86352197848307851633119723520000 ≤ (-54711303295647219879182860705539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77366081696613046303879369588736 rfl
  have hInt80 : (-54711303295647219879182860705539 : Int) * 1099511627776 < ((-696632114102 : Int)+1) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8986116151694805329240353931263 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.lo))) = N3.frac (-696632114102) 1099511627776 := root129_rdn_cert (-696632114102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-696632114099 : Int)-1) * 86352197848307851633119723520000 < (-54711303295502021526933867338393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64308962631681070605765581996031 rfl
  have hInt84 : (-54711303295502021526933867338393 : Int) * 1099511627776 ≤ (-696632114099 : Int) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22043235216626781027354141523968 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.hi))) = N3.frac (-696632114099) 1099511627776 := root129_rup_cert (-696632114099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P05.g.lo = N3.frac (-348316057051) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-696632114102 : Int) * 549755813888 = (-348316057051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.lo))) = q11EdgeS002G014082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P05.g.hi = N3.frac (-696632114099) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-696632114099 : Int) * 1099511627776 = (-696632114099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P05AtanValue.hi))) = q11EdgeS002G014082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P05.l.lo = N3.frac (930824375209) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (930824375209 : Int) * 2199023255552 = (930824375209 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.lo) = q11EdgeS002G014082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P05.l.hi = N3.frac (930824375211) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (930824375211 : Int) * 2199023255552 = (930824375211 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P05LogValue.hi) = q11EdgeS002G014082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P05.a.lo = N3.frac (1607777241163) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607777241163 : Int) * 1099511627776 = (1607777241163 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082P05AtanValue.lo = q11EdgeS002G014082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P05.a.hi = N3.frac (1607777241165) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1607777241165 : Int) * 1099511627776 = (1607777241165 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082P05AtanValue.hi = q11EdgeS002G014082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P05_exact : edge (q11EdgeS002G014082X - pinnedEdge 5) q11EdgeS002G014082Y = q11EdgeS002G014082P05 := by
  rw [q11EdgeS002G014082P05U_exact]
  exact q11EdgeS002G014082P05AtU_exact

end Li2Lean.P0.Q11Data
end
