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
def q11EdgeS002G014082P01U : Rat := ((79243406375617594823 : Rat) / 39268433214741822500)
def q11EdgeS002G014082P01LogArgument : Rat := ((6321702390395161563672067441615396401329 : Rat) / 1542009847140638784392335330621506250000)
def q11EdgeS002G014082P01AtanArgument : Rat := ((79243406375617594823 : Rat) / 6494993178125000000)
theorem q11EdgeS002G014082P01U_exact : q11EdgeS002G014082X - pinnedEdge 1 = q11EdgeS002G014082P01U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (12 : Int) * 78536866429483645000) * (39268433214741822500 : Int) = (79243406375617594823 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 1) = N3.frac (79243406375617594823) (39268433214741822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P01U = N3.frac (79243406375617594823) (39268433214741822500) := rfl
  have hInt9 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79243406375617594823 : Int) * 39268433214741822500 = (79243406375617594823 : Int) * 39268433214741822500 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 1) = q11EdgeS002G014082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P01LogArgument_exact : q11EdgeS002G014082P01U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P01LogArgument := by
  have hBridge1 : q11EdgeS002G014082P01U = N3.frac (79243406375617594823) (39268433214741822500) := rfl
  have hInt2 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79243406375617594823 : Int) * (79243406375617594823 : Int) * (1542009847140638784392335330621506250000 : Int) = (6279517454011271275693551816615396401329 : Int) * 39268433214741822500 * 39268433214741822500 := rfl
  have hBridge6 : (q11EdgeS002G014082P01U * q11EdgeS002G014082P01U) = N3.frac (6279517454011271275693551816615396401329) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01U ^ 2) = (q11EdgeS002G014082P01U * q11EdgeS002G014082P01U) := pow_two q11EdgeS002G014082P01U
  have hBridge8 : (q11EdgeS002G014082P01U ^ 2) = N3.frac (6279517454011271275693551816615396401329) (1542009847140638784392335330621506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6279517454011271275693551816615396401329 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 1542009847140638784392335330621506250000) * (1542009847140638784392335330621506250000 : Int) = (6321702390395161563672067441615396401329 : Int) * 1542009847140638784392335330621506250000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P01U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (6321702390395161563672067441615396401329) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P01LogArgument = N3.frac (6321702390395161563672067441615396401329) (1542009847140638784392335330621506250000) := rfl
  have hInt23 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6321702390395161563672067441615396401329 : Int) * 1542009847140638784392335330621506250000 = (6321702390395161563672067441615396401329 : Int) * 1542009847140638784392335330621506250000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P01U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P01AtanArgument_exact : q11EdgeS002G014082P01U / q11EdgeS002G014082Y = q11EdgeS002G014082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P01U = N3.frac (79243406375617594823) (39268433214741822500) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79243406375617594823 : Int) * 15707373285896729 * (6494993178125000000 : Int) = (79243406375617594823 : Int) * 39268433214741822500 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P01U / q11EdgeS002G014082Y) = N3.frac (79243406375617594823) (6494993178125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P01AtanArgument = N3.frac (79243406375617594823) (6494993178125000000) := rfl
  have hInt10 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79243406375617594823 : Int) * 6494993178125000000 = (79243406375617594823 : Int) * 6494993178125000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P01U / q11EdgeS002G014082Y) = q11EdgeS002G014082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P01LogK : Int := 2
def q11EdgeS002G014082P01LogDown : Rat := ((563451758955 : Rat) / 549755813888)
def q11EdgeS002G014082P01LogUp : Rat := ((1126903517911 : Rat) / 1099511627776)
def q11EdgeS002G014082P01LogY : Rat := ((13695945067 : Rat) / 1113207572843)
theorem q11EdgeS002G014082P01LogK_exact : logRed q11EdgeS002G014082P01LogArgument = q11EdgeS002G014082P01LogK := by
  have hBridge1 : q11EdgeS002G014082P01LogArgument = N3.frac (6321702390395161563672067441615396401329) (1542009847140638784392335330621506250000) := rfl
  have hInt2 : (1542009847140638784392335330621506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (604546587655778137843555357552034682769 : Int) * 6321702390395161563672067441615396401329 + (-2478430092632350959803453405252757405556 : Int) * 1542009847140638784392335330621506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P01LogArgument.num = (6321702390395161563672067441615396401329 : Int) ∧ q11EdgeS002G014082P01LogArgument.den = (1542009847140638784392335330621506250000 : Nat) := N3.canonical hInt2 (604546587655778137843555357552034682769) (-2478430092632350959803453405252757405556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6321702390395161563672067441615396401329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6321702390395161563672067441615396401329 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6321702390395161563672067441615396401329 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1542009847140638784392335330621506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1542009847140638784392335330621506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1542009847140638784392335330621506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6321702390395161563672067441615396401329 : Int) * 1 * (6168039388562555137569341322486025000000 : Int) = (6321702390395161563672067441615396401329 : Int) * 1542009847140638784392335330621506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P01LogArgument / pow2z (2 : Int)) = N3.frac (6321702390395161563672067441615396401329) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6321702390395161563672067441615396401329 : Int) * 3 ≤ (4 : Int) * 6168039388562555137569341322486025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5707050383064735859261162965097910796013 rfl
  have hBridge42 : (q11EdgeS002G014082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt45 : (2 : Int) * 6168039388562555137569341322486025000000 ≤ (6321702390395161563672067441615396401329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6629028394060374415877519679874139203987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6321702390395161563672067441615396401329 : Int) - (Nat.log2 1542009847140638784392335330621506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G014082P01LogDown_exact : rdn (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK) = q11EdgeS002G014082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogArgument = N3.frac (6321702390395161563672067441615396401329) (1542009847140638784392335330621506250000) := rfl
  have hInt10 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6321702390395161563672067441615396401329 : Int) * 1 * (6168039388562555137569341322486025000000 : Int) = (6321702390395161563672067441615396401329 : Int) * 1542009847140638784392335330621506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK) = N3.frac (6321702390395161563672067441615396401329) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6168039388562555137569341322486025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126903517910 : Int) * 6168039388562555137569341322486025000000 ≤ (6321702390395161563672067441615396401329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225516122349597722762980856533609714304 rfl
  have hInt18 : (6321702390395161563672067441615396401329 : Int) * 1099511627776 < ((1126903517910 : Int)+1) * 6168039388562555137569341322486025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5942523266212957414806360465952415285695 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK)) = N3.frac (1126903517910) 1099511627776 := root129_rdn_cert (1126903517910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P01LogDown = N3.frac (563451758955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126903517910 : Int) * 549755813888 = (563451758955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK)) = q11EdgeS002G014082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P01LogUp_exact : rup (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK) = q11EdgeS002G014082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogArgument = N3.frac (6321702390395161563672067441615396401329) (1542009847140638784392335330621506250000) := rfl
  have hInt10 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6321702390395161563672067441615396401329 : Int) * 1 * (6168039388562555137569341322486025000000 : Int) = (6321702390395161563672067441615396401329 : Int) * 1542009847140638784392335330621506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK) = N3.frac (6321702390395161563672067441615396401329) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6168039388562555137569341322486025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126903517911 : Int)-1) * 6168039388562555137569341322486025000000 < (6321702390395161563672067441615396401329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225516122349597722762980856533609714303 rfl
  have hInt18 : (6321702390395161563672067441615396401329 : Int) * 1099511627776 ≤ (1126903517911 : Int) * 6168039388562555137569341322486025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5942523266212957414806360465952415285696 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK)) = N3.frac (1126903517911) 1099511627776 := root129_rup_cert (1126903517911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P01LogUp = N3.frac (1126903517911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126903517911 : Int) * 1099511627776 = (1126903517911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P01LogArgument / pow2z q11EdgeS002G014082P01LogK)) = q11EdgeS002G014082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P01LogY_exact : logCoordinate q11EdgeS002G014082P01LogDown = q11EdgeS002G014082P01LogY := by
  have hBridge1 : q11EdgeS002G014082P01LogDown = N3.frac (563451758955) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((563451758955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (13695945067 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P01LogDown - (1 : Rat)) = N3.frac (13695945067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((563451758955 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1113207572843 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P01LogDown + (1 : Rat)) = N3.frac (1113207572843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13695945067 : Int) * 549755813888 * (1113207572843 : Int) = (13695945067 : Int) * 549755813888 * (1113207572843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P01LogDown - (1 : Rat)) / (q11EdgeS002G014082P01LogDown + (1 : Rat))) = N3.frac (13695945067) (1113207572843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P01LogDown = ((q11EdgeS002G014082P01LogDown - (1 : Rat)) / (q11EdgeS002G014082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P01LogDown = N3.frac (13695945067) (1113207572843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt23 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13695945067 : Int) * 1113207572843 = (13695945067 : Int) * 1113207572843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P01LogDown = q11EdgeS002G014082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P01LogH0 : Rat := ((1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876 : Rat) / 1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255)
def q11EdgeS002G014082P01LogH1 : Rat := ((389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989 : Rat) / 1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495)
def q11EdgeS002G014082P01LogH2 : Rat := ((188425235003123758423708383396008227270806629966266944630121415272012218016 : Rat) / 942024311909465680102203863469322069022946303357338101784363964426923397255)
def q11EdgeS002G014082P01LogH3 : Rat := ((152051579404670936229548668752993039100008787168319 : Rat) / 1064235747814231903872213030745410313187842628320293)
def q11EdgeS002G014082P01LogH4 : Rat := ((13633230312786539196839540 : Rat) / 122683878923265311959162251)
def q11EdgeS002G014082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P01LogP1 : Rat := ((187578911278281634489 : Rat) / 1239231100235003151102649)
def q11EdgeS002G014082P01LogP2 : Rat := ((35185847956345452974933991051869394291121 : Rat) / 1535693719789656426944030347395974477904534817201)
def q11EdgeS002G014082P01LogP3 : Rat := ((6600123052054430889013081311381124072156409571518557380072169 : Rat) / 1903079417998920565863038108018832462672618794661289094513866594801865449)
def q11EdgeS002G014082P01LogP4 : Rat := ((1238043896407059489640069914332572778844383493917216840064858851949775786099436641 : Rat) / 2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401)
def q11EdgeS002G014082P01LogP5 : Rat := ((232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449 : Rat) / 2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249)
def q11EdgeS002G014082P01LogP6 : Rat := ((43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561 : Rat) / 3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601)
theorem q11EdgeS002G014082P01LogH6_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 6 0 = q11EdgeS002G014082P01LogH6 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P01LogH5_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 5 1 = q11EdgeS002G014082P01LogH5 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187578911278281634489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1239231100235003151102649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH6)) = q11EdgeS002G014082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 5 0 q11EdgeS002G014082P01LogH6 q11EdgeS002G014082P01LogH5 q11EdgeS002G014082P01LogH6_exact hBridge32
theorem q11EdgeS002G014082P01LogH4_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 4 2 = q11EdgeS002G014082P01LogH4 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH4 = N3.frac (13633230312786539196839540) (122683878923265311959162251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13631542102585034662129139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187578911278281634489 : Int) * (1 : Int) * (13631542102585034662129139 : Int) = (187578911278281634489 : Int) * 1239231100235003151102649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH5) = N3.frac (187578911278281634489) (13631542102585034662129139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13631542102585034662129139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122683878923265311959162251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13631542102585034662129139 + (187578911278281634489 : Int) * 9) * (122683878923265311959162251 : Int) = (13633230312786539196839540 : Int) * 9 * 13631542102585034662129139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH5)) = N3.frac (13633230312786539196839540) (122683878923265311959162251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122683878923265311959162251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122683878923265311959162251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13633230312786539196839540 : Int) * 122683878923265311959162251 = (13633230312786539196839540 : Int) * 122683878923265311959162251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH5)) = q11EdgeS002G014082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 4 1 q11EdgeS002G014082P01LogH5 q11EdgeS002G014082P01LogH4 q11EdgeS002G014082P01LogH5_exact hBridge32
theorem q11EdgeS002G014082P01LogH3_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 3 3 = q11EdgeS002G014082P01LogH3 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH3 = N3.frac (152051579404670936229548668752993039100008787168319) (1064235747814231903872213030745410313187842628320293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P01LogH4 = N3.frac (13633230312786539196839540) (122683878923265311959162251) := rfl
  have hInt19 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122683878923265311959162251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152033678259175986267459004392201473312548946902899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187578911278281634489 : Int) * (13633230312786539196839540 : Int) * (152033678259175986267459004392201473312548946902899 : Int) = (2557306499278566012809194398795112494262895060 : Int) * 1239231100235003151102649 * 122683878923265311959162251 := rfl
  have hBridge23 : ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH4) = N3.frac (2557306499278566012809194398795112494262895060) (152033678259175986267459004392201473312548946902899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152033678259175986267459004392201473312548946902899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1064235747814231903872213030745410313187842628320293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152033678259175986267459004392201473312548946902899 + (2557306499278566012809194398795112494262895060 : Int) * 7) * (1064235747814231903872213030745410313187842628320293 : Int) = (152051579404670936229548668752993039100008787168319 : Int) * 7 * 152033678259175986267459004392201473312548946902899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH4)) = N3.frac (152051579404670936229548668752993039100008787168319) (1064235747814231903872213030745410313187842628320293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1064235747814231903872213030745410313187842628320293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1064235747814231903872213030745410313187842628320293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152051579404670936229548668752993039100008787168319 : Int) * 1064235747814231903872213030745410313187842628320293 = (152051579404670936229548668752993039100008787168319 : Int) * 1064235747814231903872213030745410313187842628320293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH4)) = q11EdgeS002G014082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 3 2 q11EdgeS002G014082P01LogH4 q11EdgeS002G014082P01LogH3 q11EdgeS002G014082P01LogH4_exact hBridge32
theorem q11EdgeS002G014082P01LogH2_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 2 4 = q11EdgeS002G014082P01LogH2 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH2 = N3.frac (188425235003123758423708383396008227270806629966266944630121415272012218016) (942024311909465680102203863469322069022946303357338101784363964426923397255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P01LogH3 = N3.frac (152051579404670936229548668752993039100008787168319) (1064235747814231903872213030745410313187842628320293) := rfl
  have hInt19 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1064235747814231903872213030745410313187842628320293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188404862381893136020440772693864413804589260671467620356872792885384679451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187578911278281634489 : Int) * (152051579404670936229548668752993039100008787168319 : Int) * (188404862381893136020440772693864413804589260671467620356872792885384679451 : Int) = (4074524246124480653522140428762693243473858959864854649724477325507713 : Int) * 1239231100235003151102649 * 1064235747814231903872213030745410313187842628320293 := rfl
  have hBridge23 : ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH3) = N3.frac (4074524246124480653522140428762693243473858959864854649724477325507713) (188404862381893136020440772693864413804589260671467620356872792885384679451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188404862381893136020440772693864413804589260671467620356872792885384679451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (942024311909465680102203863469322069022946303357338101784363964426923397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188404862381893136020440772693864413804589260671467620356872792885384679451 + (4074524246124480653522140428762693243473858959864854649724477325507713 : Int) * 5) * (942024311909465680102203863469322069022946303357338101784363964426923397255 : Int) = (188425235003123758423708383396008227270806629966266944630121415272012218016 : Int) * 5 * 188404862381893136020440772693864413804589260671467620356872792885384679451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH3)) = N3.frac (188425235003123758423708383396008227270806629966266944630121415272012218016) (942024311909465680102203863469322069022946303357338101784363964426923397255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (942024311909465680102203863469322069022946303357338101784363964426923397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (942024311909465680102203863469322069022946303357338101784363964426923397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188425235003123758423708383396008227270806629966266944630121415272012218016 : Int) * 942024311909465680102203863469322069022946303357338101784363964426923397255 = (188425235003123758423708383396008227270806629966266944630121415272012218016 : Int) * 942024311909465680102203863469322069022946303357338101784363964426923397255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH3)) = q11EdgeS002G014082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 2 3 q11EdgeS002G014082P01LogH3 q11EdgeS002G014082P01LogH2 q11EdgeS002G014082P01LogH3_exact hBridge32
theorem q11EdgeS002G014082P01LogH1_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 1 5 = q11EdgeS002G014082P01LogH1 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH1 = N3.frac (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989) (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P01LogH2 = N3.frac (188425235003123758423708383396008227270806629966266944630121415272012218016) (942024311909465680102203863469322069022946303357338101784363964426923397255) := rfl
  have hInt19 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (942024311909465680102203863469322069022946303357338101784363964426923397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187578911278281634489 : Int) * (188425235003123758423708383396008227270806629966266944630121415272012218016 : Int) * (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) = (35344600439240318578989509653892056158631447783663772829486045159865069618553347141470692753824 : Int) * 1239231100235003151102649 * 942024311909465680102203863469322069022946303357338101784363964426923397255 := rfl
  have hBridge23 : ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH2) = N3.frac (35344600439240318578989509653892056158631447783663772829486045159865069618553347141470692753824) (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 + (35344600439240318578989509653892056158631447783663772829486045159865069618553347141470692753824 : Int) * 3) * (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) = (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989 : Int) * 3 * 1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH2)) = N3.frac (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989) (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989 : Int) * 1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 = (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989 : Int) * 1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH2)) = q11EdgeS002G014082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 1 4 q11EdgeS002G014082P01LogH2 q11EdgeS002G014082P01LogH1 q11EdgeS002G014082P01LogH2_exact hBridge32
theorem q11EdgeS002G014082P01LogH0_exact : hsum (q11EdgeS002G014082P01LogY ^ 2) 0 6 = q11EdgeS002G014082P01LogH0 := by
  have hBridge1 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt2 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge6 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge8 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P01LogH0 = N3.frac (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876) (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P01LogH1 = N3.frac (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989) (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495) := rfl
  have hInt19 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (187578911278281634489 : Int) * (389163952765668885945022763274623377524844389843097697973516841519209466462049458238811140796029989 : Int) * (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) = (72998950568536788671980905391417301049625701564731131063398333619316426993376648422796923052640290016863912901180690621 : Int) * 1239231100235003151102649 * 1167385824495688936879331321294908456406057275185942102602062066422148804177292714675009010309828495 := rfl
  have hBridge23 : ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH1) = N3.frac (72998950568536788671980905391417301049625701564731131063398333619316426993376648422796923052640290016863912901180690621) (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 + (72998950568536788671980905391417301049625701564731131063398333619316426993376648422796923052640290016863912901180690621 : Int) * 1) * (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) = (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876 : Int) * 1 * 1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH1)) = N3.frac (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876) (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876 : Int) * 1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 = (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876 : Int) * 1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P01LogY ^ 2) * q11EdgeS002G014082P01LogH1)) = q11EdgeS002G014082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 0 5 q11EdgeS002G014082P01LogH1 q11EdgeS002G014082P01LogH0 q11EdgeS002G014082P01LogH1_exact hBridge32
theorem q11EdgeS002G014082P01LogP0_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P01LogP0 := by
  have hBridge1 : q11EdgeS002G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P01LogP1_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P01LogP1 := by
  have hBridge1 : q11EdgeS002G014082P01LogP1 = N3.frac (187578911278281634489) (1239231100235003151102649) := rfl
  have hBridge2 : q11EdgeS002G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt4 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge8 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge10 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (187578911278281634489 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1 * 1239231100235003151102649 := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogP0 * (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187578911278281634489 : Int) * 1239231100235003151102649 = (187578911278281634489 : Int) * 1239231100235003151102649 := rfl
  have hBridge19 : (q11EdgeS002G014082P01LogP0 * (q11EdgeS002G014082P01LogY ^ 2)) = q11EdgeS002G014082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 0 q11EdgeS002G014082P01LogP0 q11EdgeS002G014082P01LogP1 q11EdgeS002G014082P01LogP0_exact hBridge19
theorem q11EdgeS002G014082P01LogP2_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P01LogP2 := by
  have hBridge1 : q11EdgeS002G014082P01LogP2 = N3.frac (35185847956345452974933991051869394291121) (1535693719789656426944030347395974477904534817201) := rfl
  have hBridge2 : q11EdgeS002G014082P01LogP1 = N3.frac (187578911278281634489) (1239231100235003151102649) := rfl
  have hBridge3 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt4 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge8 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge10 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge9.trans hBridge8
  have hInt11 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1535693719789656426944030347395974477904534817201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187578911278281634489 : Int) * (187578911278281634489 : Int) * (1535693719789656426944030347395974477904534817201 : Int) = (35185847956345452974933991051869394291121 : Int) * 1239231100235003151102649 * 1239231100235003151102649 := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogP1 * (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (35185847956345452974933991051869394291121) (1535693719789656426944030347395974477904534817201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535693719789656426944030347395974477904534817201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1535693719789656426944030347395974477904534817201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35185847956345452974933991051869394291121 : Int) * 1535693719789656426944030347395974477904534817201 = (35185847956345452974933991051869394291121 : Int) * 1535693719789656426944030347395974477904534817201 := rfl
  have hBridge19 : (q11EdgeS002G014082P01LogP1 * (q11EdgeS002G014082P01LogY ^ 2)) = q11EdgeS002G014082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 1 q11EdgeS002G014082P01LogP1 q11EdgeS002G014082P01LogP2 q11EdgeS002G014082P01LogP1_exact hBridge19
theorem q11EdgeS002G014082P01LogP3_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P01LogP3 := by
  have hBridge1 : q11EdgeS002G014082P01LogP3 = N3.frac (6600123052054430889013081311381124072156409571518557380072169) (1903079417998920565863038108018832462672618794661289094513866594801865449) := rfl
  have hBridge2 : q11EdgeS002G014082P01LogP2 = N3.frac (35185847956345452974933991051869394291121) (1535693719789656426944030347395974477904534817201) := rfl
  have hBridge3 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt4 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge8 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge10 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge9.trans hBridge8
  have hInt11 : (1535693719789656426944030347395974477904534817201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1903079417998920565863038108018832462672618794661289094513866594801865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35185847956345452974933991051869394291121 : Int) * (187578911278281634489 : Int) * (1903079417998920565863038108018832462672618794661289094513866594801865449 : Int) = (6600123052054430889013081311381124072156409571518557380072169 : Int) * 1535693719789656426944030347395974477904534817201 * 1239231100235003151102649 := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogP2 * (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (6600123052054430889013081311381124072156409571518557380072169) (1903079417998920565863038108018832462672618794661289094513866594801865449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1903079417998920565863038108018832462672618794661289094513866594801865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1903079417998920565863038108018832462672618794661289094513866594801865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6600123052054430889013081311381124072156409571518557380072169 : Int) * 1903079417998920565863038108018832462672618794661289094513866594801865449 = (6600123052054430889013081311381124072156409571518557380072169 : Int) * 1903079417998920565863038108018832462672618794661289094513866594801865449 := rfl
  have hBridge19 : (q11EdgeS002G014082P01LogP2 * (q11EdgeS002G014082P01LogY ^ 2)) = q11EdgeS002G014082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 2 q11EdgeS002G014082P01LogP2 q11EdgeS002G014082P01LogP3 q11EdgeS002G014082P01LogP2_exact hBridge19
theorem q11EdgeS002G014082P01LogP4_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P01LogP4 := by
  have hBridge1 : q11EdgeS002G014082P01LogP4 = N3.frac (1238043896407059489640069914332572778844383493917216840064858851949775786099436641) (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401) := rfl
  have hBridge2 : q11EdgeS002G014082P01LogP3 = N3.frac (6600123052054430889013081311381124072156409571518557380072169) (1903079417998920565863038108018832462672618794661289094513866594801865449) := rfl
  have hBridge3 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt4 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge8 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge10 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge9.trans hBridge8
  have hInt11 : (1903079417998920565863038108018832462672618794661289094513866594801865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6600123052054430889013081311381124072156409571518557380072169 : Int) * (187578911278281634489 : Int) * (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 : Int) = (1238043896407059489640069914332572778844383493917216840064858851949775786099436641 : Int) * 1903079417998920565863038108018832462672618794661289094513866594801865449 * 1239231100235003151102649 := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogP3 * (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (1238043896407059489640069914332572778844383493917216840064858851949775786099436641) (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238043896407059489640069914332572778844383493917216840064858851949775786099436641 : Int) * 2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 = (1238043896407059489640069914332572778844383493917216840064858851949775786099436641 : Int) * 2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 := rfl
  have hBridge19 : (q11EdgeS002G014082P01LogP3 * (q11EdgeS002G014082P01LogY ^ 2)) = q11EdgeS002G014082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 3 q11EdgeS002G014082P01LogP3 q11EdgeS002G014082P01LogP4 q11EdgeS002G014082P01LogP3_exact hBridge19
theorem q11EdgeS002G014082P01LogP5_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P01LogP5 := by
  have hBridge1 : q11EdgeS002G014082P01LogP5 = N3.frac (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449) (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249) := rfl
  have hBridge2 : q11EdgeS002G014082P01LogP4 = N3.frac (1238043896407059489640069914332572778844383493917216840064858851949775786099436641) (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401) := rfl
  have hBridge3 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt4 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge8 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge10 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge9.trans hBridge8
  have hInt11 : (2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1238043896407059489640069914332572778844383493917216840064858851949775786099436641 : Int) * (187578911278281634489 : Int) * (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 : Int) = (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449 : Int) * 2358355201001391791675416810696784760416277323607963843640529427115452129651096393282846485474401 * 1239231100235003151102649 := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogP4 * (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449) (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449 : Int) * 2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 = (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449 : Int) * 2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 := rfl
  have hBridge19 : (q11EdgeS002G014082P01LogP4 * (q11EdgeS002G014082P01LogY ^ 2)) = q11EdgeS002G014082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 4 q11EdgeS002G014082P01LogP4 q11EdgeS002G014082P01LogP5 q11EdgeS002G014082P01LogP4_exact hBridge19
theorem q11EdgeS002G014082P01LogP6_exact : (q11EdgeS002G014082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P01LogP6 := by
  have hBridge1 : q11EdgeS002G014082P01LogP6 = N3.frac (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561) (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601) := rfl
  have hBridge2 : q11EdgeS002G014082P01LogP5 = N3.frac (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449) (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249) := rfl
  have hBridge3 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hInt4 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge8 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge10 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge9.trans hBridge8
  have hInt11 : (2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232230926202757910840186805749664111752575854684730418275043084328533790742364933125104025339575911449 : Int) * (187578911278281634489 : Int) * (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 : Int) = (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561 : Int) * 2922547110481896755183545846735118730889704590107572504324569929487281176891083596075576690008335525080950873725012788249 * 1239231100235003151102649 := rfl
  have hBridge15 : (q11EdgeS002G014082P01LogP5 * (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561) (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561 : Int) * 3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 = (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561 : Int) * 3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 := rfl
  have hBridge19 : (q11EdgeS002G014082P01LogP5 * (q11EdgeS002G014082P01LogY ^ 2)) = q11EdgeS002G014082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01LogY ^ 2) 5 q11EdgeS002G014082P01LogP5 q11EdgeS002G014082P01LogP6 q11EdgeS002G014082P01LogP5_exact hBridge19
def q11EdgeS002G014082P01LogPositive : QI := ⟨((1551303018731 : Rat) / 1099511627776), ((1551303018733 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P01LogPositive_exact : logPos q11EdgeS002G014082P01LogArgument q11EdgeS002G014082P01LogK = q11EdgeS002G014082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P01LogArgument q11EdgeS002G014082P01LogK q11EdgeS002G014082P01LogDown q11EdgeS002G014082P01LogUp q11EdgeS002G014082P01LogY q11EdgeS002G014082P01LogH0 q11EdgeS002G014082P01LogP6 q11EdgeS002G014082P01LogPositive
    q11EdgeS002G014082P01LogDown_exact q11EdgeS002G014082P01LogUp_exact q11EdgeS002G014082P01LogY_exact q11EdgeS002G014082P01LogH0_exact q11EdgeS002G014082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01LogDown = N3.frac (563451758955) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G014082P01LogUp = N3.frac (1126903517911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P01LogY = N3.frac (13695945067) (1113207572843) := rfl
  have hBridge7 : q11EdgeS002G014082P01LogH0 = N3.frac (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876) (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255) := rfl
  have hBridge8 : q11EdgeS002G014082P01LogP6 = N3.frac (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561) (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (563451758955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563451758954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1113207572843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113207572842 rfl
  have hInt15 : (0 : Int) * 1113207572843 ≤ (13695945067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13695945067 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G014082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13695945067 : Int) * (1446733818639107430604527175039275189091453397804813120771725513429823498988079756705833258477178725205087546406782510873876 : Int) * (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) = (19814386906652356067471118790846606557292583375525218890290389278737233401646470435657817186565051893549967344513106505144935861369692 : Int) * 1113207572843 * 1446660819688538893815855194133883771790403772103248389640662115096204182561086380057410461554126084915070682493881330183255 := rfl
  have hBridge21 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0) = N3.frac (19814386906652356067471118790846606557292583375525218890290389278737233401646470435657817186565051893549967344513106505144935861369692) (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19814386906652356067471118790846606557292583375525218890290389278737233401646470435657817186565051893549967344513106505144935861369692 : Int) * (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) = (39628773813304712134942237581693213114585166751050437780580778557474466803292940871315634373130103787099934689026213010289871722739384 : Int) * 1 * 1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) = N3.frac (39628773813304712134942237581693213114585166751050437780580778557474466803292940871315634373130103787099934689026213010289871722739384) (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4031716413763056115987621611857537434653055814309337356294845232724843376566072016044347793996394916558885571808553382439979698306858605973250079101038831643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13695945067 : Int) * (43561624302260295834635145707272648268438952247907143386230008824343160157994940068847250122285181561086309935119648364561 : Int) * (4031716413763056115987621611857537434653055814309337356294845232724843376566072016044347793996394916558885571808553382439979698306858605973250079101038831643 : Int) = (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * 1113207572843 * 3621711271211110226221723625818657670869604359613771007605431804692633158993803774641025539102253238262815276604137313811490982890809610299971601 := rfl
  have hBridge31 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) = N3.frac (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587) (4031716413763056115987621611857537434653055814309337356294845232724843376566072016044347793996394916558885571808553382439979698306858605973250079101038831643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1113207572843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13695945067 : Int) * (13695945067 : Int) * (1239231100235003151102649 : Int) = (187578911278281634489 : Int) * 1113207572843 * 1113207572843 := rfl
  have hBridge36 : (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) = N3.frac (187578911278281634489) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G014082P01LogY ^ 2) = (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogY) := pow_two q11EdgeS002G014082P01LogY
  have hBridge38 : (q11EdgeS002G014082P01LogY ^ 2) = N3.frac (187578911278281634489) (1239231100235003151102649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1239231100235003151102649 - (187578911278281634489 : Int) * 1) * (1239231100235003151102649 : Int) = (1239043521323724869468160 : Int) * 1 * 1239231100235003151102649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2)) = N3.frac (1239043521323724869468160) (1239231100235003151102649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4031716413763056115987621611857537434653055814309337356294845232724843376566072016044347793996394916558885571808553382439979698306858605973250079101038831643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1239231100235003151102649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4031106144237595500247602016286760235501260984960857400295566890549708794947674089588968386902590500003714128294318455583909715186677999122827855136942981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1239043521323724869468160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * 1239231100235003151102649 * (4031106144237595500247602016286760235501260984960857400295566890549708794947674089588968386902590500003714128294318455583909715186677999122827855136942981120 : Int) = (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * 4031716413763056115987621611857537434653055814309337356294845232724843376566072016044347793996394916558885571808553382439979698306858605973250079101038831643 * (1239043521323724869468160 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))) = N3.frac (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587) (4031106144237595500247602016286760235501260984960857400295566890549708794947674089588968386902590500003714128294318455583909715186677999122827855136942981120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4031106144237595500247602016286760235501260984960857400295566890549708794947674089588968386902590500003714128294318455583909715186677999122827855136942981120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * (2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 : Int) = (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * 1 * 4031106144237595500247602016286760235501260984960857400295566890549708794947674089588968386902590500003714128294318455583909715186677999122827855136942981120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2)))) = N3.frac (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587) (2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G014082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G014082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G014082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G014082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1126903517911 : Int) * 549755813888 - (563451758955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G014082P01LogUp - q11EdgeS002G014082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126903517910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (563451758955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1126903517910 : Int) = (1 : Int) * 1099511627776 * (563451758955 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G014082P01LogUp - q11EdgeS002G014082P01LogDown) / q11EdgeS002G014082P01LogDown) = N3.frac (1) (1126903517910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((39628773813304712134942237581693213114585166751050437780580778557474466803292940871315634373130103787099934689026213010289871722739384 : Int) * 2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 - (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * 1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965) * (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) = (545575282793094297771833018608955175748561357299938291335675979409146315340725650291871107433007023443885093247518519189305186516737537904569878913902790359 : Int) * 1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 * 2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) = N3.frac (545575282793094297771833018608955175748561357299938291335675979409146315340725650291871107433007023443885093247518519189305186516737537904569878913902790359) (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G014082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((545575282793094297771833018608955175748561357299938291335675979409146315340725650291871107433007023443885093247518519189305186516737537904569878913902790359 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160) * (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 : Int) = (2983209965264403469851406739704875079384073166400593305224997061731081805646585419568498343223909135840789832280369087332288035024757549172370034403866769852050357129857319 : Int) * 22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogK : Rat) * L2.lo)) = N3.frac (2983209965264403469851406739704875079384073166400593305224997061731081805646585419568498343223909135840789832280369087332288035024757549172370034403866769852050357129857319) (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((39628773813304712134942237581693213114585166751050437780580778557474466803292940871315634373130103787099934689026213010289871722739384 : Int) * 2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 + (596617613473049215686331871594347053076152559830372401534698565085129173881081740046889135688826879168759405717135038073383845570587 : Int) * 1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965) * (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) = (545575282793094297771846144196451582831306456601113366970843654765462583533559413660302980274832407242166124808503673380646899223663314875407493358505343273 : Int) * 1610433779812543249209752263252135325179861495662008853027829818085708167511171836724974938902465064660299950250801125771773574951343965 * 2015553072118797750123801008143380117750630492480428700147783445274854397473837044794484193451295250001857064147159227791954857593338999561413927568471490560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) = N3.frac (545575282793094297771846144196451582831306456601113366970843654765462583533559413660302980274832407242166124808503673380646899223663314875407493358505343273) (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126903517910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((545575282793094297771846144196451582831306456601113366970843654765462583533559413660302980274832407242166124808503673380646899223663314875407493358505343273 : Int) * 1126903517910 + (1 : Int) * 22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160) * (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) = (545575282812768638512592208597351746571551516366628262449394336062293160305916379788546387217751572707782297143432778833809901059723048960621437169127831849 : Int) * 22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 * 1126903517910 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogUp - q11EdgeS002G014082P01LogDown) / q11EdgeS002G014082P01LogDown)) = N3.frac (545575282812768638512592208597351746571551516366628262449394336062293160305916379788546387217751572707782297143432778833809901059723048960621437169127831849) (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G014082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((545575282812768638512592208597351746571551516366628262449394336062293160305916379788546387217751572707782297143432778833809901059723048960621437169127831849 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160) * (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 : Int) = (2983209965266279761201304253816871741650395662933590849866895429373266661715047978819589544675131456802682518757252284653659644708197091376986062724396564495485940855453401 : Int) * 22171083793306775251361811089577181295256935417284715701625617898023398372212207492739326127964247750020427705618751505711503433526728995175553203253186396160 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogUp - q11EdgeS002G014082P01LogDown) / q11EdgeS002G014082P01LogDown)) + ((q11EdgeS002G014082P01LogK : Rat) * L2.hi)) = N3.frac (2983209965266279761201304253816871741650395662933590849866895429373266661715047978819589544675131456802682518757252284653659644708197091376986062724396564495485940855453401) (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1551303018731 : Int) * 2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 ≤ (2983209965264403469851406739704875079384073166400593305224997061731081805646585419568498343223909135840789832280369087332288035024757549172370034403866769852050357129857319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1240408228318133148451883904373503231840306493173551337747635026045198781060112765396176409260417270789778625657412978342479385109727104096785772978954858971548224317292544 rfl
  have hInt114 : (2983209965264403469851406739704875079384073166400593305224997061731081805646585419568498343223909135840789832280369087332288035024757549172370034403866769852050357129857319 : Int) * 1099511627776 < ((1551303018731 : Int)+1) * 2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873991089738619557252024166150443653769981689779779245979783673030824165508586832223769701270841097704295977005508117096621207839828197109378892553461141028451775682707455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogK : Rat) * L2.lo))) = N3.frac (1551303018731) 1099511627776 := root129_rdn_cert (1551303018731 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1551303018733 : Int)-1) * 2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 < (2983209965266279761201304253816871741650395662933590849866895429373266661715047978819589544675131456802682518757252284653659644708197091376986062724396564495485940855453401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189013066569224554805357131772721734594265116045121971036174547900716054369547579641217884404512676323170904839193438935313912041792762656451094557403034102430860025266175 rfl
  have hInt118 : (2983209965266279761201304253816871741650395662933590849866895429373266661715047978819589544675131456802682518757252284653659644708197091376986062724396564495485940855453401 : Int) * 1099511627776 ≤ (1551303018733 : Int) * 2114399318056752705703908070523946885610288182953330583727418699076022946568699597619946110531258368494074602662921095439100592949555301206164665532416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925386251487528150898550938751225151016023066908208612691244151175306892199152017978728226126745692170903697823727656503786680907762538549713570975012965897569139974733824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogUp - q11EdgeS002G014082P01LogDown) / q11EdgeS002G014082P01LogDown)) + ((q11EdgeS002G014082P01LogK : Rat) * L2.hi))) = N3.frac (1551303018733) 1099511627776 := root129_rup_cert (1551303018733 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G014082P01LogPositive.lo = N3.frac (1551303018731) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G014082P01LogPositive.hi = N3.frac (1551303018733) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1551303018731 : Int) * 1099511627776 = (1551303018731 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogK : Rat) * L2.lo))) = q11EdgeS002G014082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1551303018733 : Int) * 1099511627776 = (1551303018733 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G014082P01LogY * q11EdgeS002G014082P01LogP6) / ((1 : Rat) - (q11EdgeS002G014082P01LogY ^ 2))))) + ((q11EdgeS002G014082P01LogUp - q11EdgeS002G014082P01LogDown) / q11EdgeS002G014082P01LogDown)) + ((q11EdgeS002G014082P01LogK : Rat) * L2.hi))) = q11EdgeS002G014082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G014082P01LogValue : QI := ⟨((1551303018731 : Rat) / 1099511627776), ((1551303018733 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G014082P01LogValue_exact : logI q11EdgeS002G014082P01LogArgument = q11EdgeS002G014082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P01LogArgument q11EdgeS002G014082P01LogK q11EdgeS002G014082P01LogPositive q11EdgeS002G014082P01LogValue q11EdgeS002G014082P01LogK_exact q11EdgeS002G014082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01LogArgument = N3.frac (6321702390395161563672067441615396401329) (1542009847140638784392335330621506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1542009847140638784392335330621506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542009847140638784392335330621506249999 rfl
  have hInt7 : (0 : Int) * 1542009847140638784392335330621506250000 < (6321702390395161563672067441615396401329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6321702390395161563672067441615396401328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P01LogPositive.lo = N3.frac (1551303018731) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P01LogPositive.hi = N3.frac (1551303018733) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G014082P01LogValue.lo = N3.frac (1551303018731) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P01LogValue.hi = N3.frac (1551303018733) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1551303018731 : Int) * 1099511627776 = (1551303018731 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P01LogPositive.lo = q11EdgeS002G014082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1551303018733 : Int) * 1099511627776 = (1551303018733 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G014082P01LogPositive.hi = q11EdgeS002G014082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P01AtanMagnitude : Rat := ((79243406375617594823 : Rat) / 6494993178125000000)
def q11EdgeS002G014082P01AtanReduced : Rat := ((6494993178125000000 : Rat) / 79243406375617594823)
def q11EdgeS002G014082P01AtanRatio : Rat := ((6494993178125000000 : Rat) / 79243406375617594823)
def q11EdgeS002G014082P01AtanDown : Rat := ((90118797869 : Rat) / 1099511627776)
def q11EdgeS002G014082P01AtanUp : Rat := ((45059398935 : Rat) / 549755813888)
def q11EdgeS002G014082P01AtanIndex : Nat := 0
theorem q11EdgeS002G014082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P01AtanArgument = q11EdgeS002G014082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P01AtanArgument = N3.frac (79243406375617594823) (6494993178125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt5 : (0 : Int) * 6494993178125000000 ≤ (79243406375617594823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79243406375617594823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P01AtanMagnitude = N3.frac (79243406375617594823) (6494993178125000000) := rfl
  have hInt8 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79243406375617594823 : Int) * 6494993178125000000 = (79243406375617594823 : Int) * 6494993178125000000 := rfl
  have hBridge11 : q11EdgeS002G014082P01AtanArgument = q11EdgeS002G014082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P01AtanMagnitude = q11EdgeS002G014082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P01AtanMagnitude = N3.frac (79243406375617594823) (6494993178125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt5 : (1 : Int) * 6494993178125000000 < (79243406375617594823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72748413197492594822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6494993178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6494993178125000000 * (79243406375617594823 : Int) = (6494993178125000000 : Int) * 1 * (79243406375617594823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P01AtanMagnitude) = N3.frac (6494993178125000000) (79243406375617594823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P01AtanReduced = N3.frac (6494993178125000000) (79243406375617594823) := rfl
  have hInt14 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6494993178125000000 : Int) * 79243406375617594823 = (6494993178125000000 : Int) * 79243406375617594823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P01AtanMagnitude) = q11EdgeS002G014082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P01AtanIndex_exact : atIdx q11EdgeS002G014082P01AtanReduced = q11EdgeS002G014082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P01AtanReduced = N3.frac (6494993178125000000) (79243406375617594823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79243406375617594823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79243406375617594822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6494993178125000000 : Int) * 8 < (1 : Int) * 79243406375617594823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27283460950617594822 rfl
  have hBridge13 : q11EdgeS002G014082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P01AtanIndex]
theorem q11EdgeS002G014082P01AtanRatio_exact : (q11EdgeS002G014082P01AtanReduced - (q11EdgeS002G014082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P01AtanReduced * ((q11EdgeS002G014082P01AtanIndex : Rat) / 4)) = q11EdgeS002G014082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P01AtanReduced = N3.frac (6494993178125000000) (79243406375617594823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6494993178125000000 : Int) * 1 - (0 : Int) * 79243406375617594823) * (79243406375617594823 : Int) = (6494993178125000000 : Int) * 79243406375617594823 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P01AtanReduced - ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6494993178125000000) (79243406375617594823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6494993178125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79243406375617594823 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P01AtanReduced * ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P01AtanReduced * ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6494993178125000000 : Int) * 1 * (79243406375617594823 : Int) = (6494993178125000000 : Int) * 79243406375617594823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P01AtanReduced - ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P01AtanReduced * ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6494993178125000000) (79243406375617594823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P01AtanRatio = N3.frac (6494993178125000000) (79243406375617594823) := rfl
  have hInt35 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79243406375617594823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6494993178125000000 : Int) * 79243406375617594823 = (6494993178125000000 : Int) * 79243406375617594823 := rfl
  have hBridge38 : ((q11EdgeS002G014082P01AtanReduced - ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P01AtanReduced * ((q11EdgeS002G014082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P01AtanDown_exact : rdn q11EdgeS002G014082P01AtanRatio = q11EdgeS002G014082P01AtanDown := by
  have hBridge1 : q11EdgeS002G014082P01AtanRatio = N3.frac (6494993178125000000) (79243406375617594823) := rfl
  have hInt2 : 0 < (79243406375617594823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90118797869 : Int) * 79243406375617594823 ≤ (6494993178125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58926347706122167813 rfl
  have hInt4 : (6494993178125000000 : Int) * 1099511627776 < ((90118797869 : Int)+1) * 79243406375617594823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20317058669495427009 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P01AtanRatio) = N3.frac (90118797869) 1099511627776 := root129_rdn_cert (90118797869 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90118797869 : Int) * 1099511627776 = (90118797869 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P01AtanRatio) = q11EdgeS002G014082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P01AtanUp_exact : rup q11EdgeS002G014082P01AtanRatio = q11EdgeS002G014082P01AtanUp := by
  have hBridge1 : q11EdgeS002G014082P01AtanRatio = N3.frac (6494993178125000000) (79243406375617594823) := rfl
  have hInt2 : 0 < (79243406375617594823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90118797870 : Int)-1) * 79243406375617594823 < (6494993178125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58926347706122167812 rfl
  have hInt4 : (6494993178125000000 : Int) * 1099511627776 ≤ (90118797870 : Int) * 79243406375617594823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20317058669495427010 rfl
  have hBridge5 : (rup q11EdgeS002G014082P01AtanRatio) = N3.frac (90118797870) 1099511627776 := root129_rup_cert (90118797870 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P01AtanUp = N3.frac (45059398935) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90118797870 : Int) * 549755813888 = (45059398935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P01AtanRatio) = q11EdgeS002G014082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P01AtanH0 : Rat := ((8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G014082P01AtanH1 : Rat := ((2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G014082P01AtanH2 : Rat := ((1218580175136623698557110636044323777880117284926442903125571732258706820893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G014082P01AtanH3 : Rat := ((143936818502836428103808259251529695590157140617775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G014082P01AtanH4 : Rat := ((13225091436196737811297487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P01AtanP1 : Rat := ((8121397729353678941161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082P01AtanP2 : Rat := ((65957101078351092140205228840158766100027921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082P01AtanP3 : Rat := ((535663850932471648443572760664346441697631996955381545511816156281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082P01AtanP4 : Rat := ((4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082P01AtanP5 : Rat := ((35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082P01AtanP6 : Rat := ((286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082P01AtanH6_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 6 0 = q11EdgeS002G014082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P01AtanH5_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 5 1 = q11EdgeS002G014082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8121397729353678941161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH6)) = q11EdgeS002G014082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P01AtanDown ^ 2) 5 0 q11EdgeS002G014082P01AtanH6 q11EdgeS002G014082P01AtanH5 q11EdgeS002G014082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61e40b6c02a15790 : q11EdgeS002G014082P01AtanH4 = N3.frac (13225091436196737811297487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanH4_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 4 2 = q11EdgeS002G014082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH4 = N3.frac (13225091436196737811297487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61e40b6c02a15790
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8121397729353678941161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8121397729353678941161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH5) = N3.frac (-8121397729353678941161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8121397729353678941161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13225091436196737811297487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH5)) = N3.frac (13225091436196737811297487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13225091436196737811297487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13225091436196737811297487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH5)) = q11EdgeS002G014082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P01AtanDown ^ 2) 4 1 q11EdgeS002G014082P01AtanH5 q11EdgeS002G014082P01AtanH4 q11EdgeS002G014082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c49469c2e2b66ad : q11EdgeS002G014082P01AtanH3 = N3.frac (143936818502836428103808259251529695590157140617775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanH3_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 3 3 = q11EdgeS002G014082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH3 = N3.frac (143936818502836428103808259251529695590157140617775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c49469c2e2b66ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P01AtanH4 = N3.frac (13225091436196737811297487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61e40b6c02a15790
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8121397729353678941161 : Int) * (13225091436196737811297487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-107406227560422971193791312483189050825740162407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH4) = N3.frac (-107406227560422971193791312483189050825740162407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-107406227560422971193791312483189050825740162407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143936818502836428103808259251529695590157140617775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH4)) = N3.frac (143936818502836428103808259251529695590157140617775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143936818502836428103808259251529695590157140617775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143936818502836428103808259251529695590157140617775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH4)) = q11EdgeS002G014082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P01AtanDown ^ 2) 3 2 q11EdgeS002G014082P01AtanH4 q11EdgeS002G014082P01AtanH3 q11EdgeS002G014082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb50f1538694c7a2 : q11EdgeS002G014082P01AtanH2 = N3.frac (1218580175136623698557110636044323777880117284926442903125571732258706820893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanH2_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 2 4 = q11EdgeS002G014082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH2 = N3.frac (1218580175136623698557110636044323777880117284926442903125571732258706820893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb50f1538694c7a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P01AtanH3 = N3.frac (143936818502836428103808259251529695590157140617775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c49469c2e2b66ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8121397729353678941161 : Int) * (143936818502836428103808259251529695590157140617775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1168968150959328368822906394103750717665811121672206970540273047415736775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH3) = N3.frac (-1168968150959328368822906394103750717665811121672206970540273047415736775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1168968150959328368822906394103750717665811121672206970540273047415736775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218580175136623698557110636044323777880117284926442903125571732258706820893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH3)) = N3.frac (1218580175136623698557110636044323777880117284926442903125571732258706820893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218580175136623698557110636044323777880117284926442903125571732258706820893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218580175136623698557110636044323777880117284926442903125571732258706820893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH3)) = q11EdgeS002G014082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P01AtanDown ^ 2) 2 3 q11EdgeS002G014082P01AtanH3 q11EdgeS002G014082P01AtanH2 q11EdgeS002G014082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36a253c966288d8c : q11EdgeS002G014082P01AtanH1 = N3.frac (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanH1_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 1 5 = q11EdgeS002G014082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH1 = N3.frac (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36a253c966288d8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P01AtanH2 = N3.frac (1218580175136623698557110636044323777880117284926442903125571732258706820893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb50f1538694c7a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8121397729353678941161 : Int) * (1218580175136623698557110636044323777880117284926442903125571732258706820893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9896574267389984116251405904590295206259972627280154560019463739940032723365231967333564712476773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH2) = N3.frac (-9896574267389984116251405904590295206259972627280154560019463739940032723365231967333564712476773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9896574267389984116251405904590295206259972627280154560019463739940032723365231967333564712476773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH2)) = N3.frac (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH2)) = q11EdgeS002G014082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P01AtanDown ^ 2) 1 4 q11EdgeS002G014082P01AtanH2 q11EdgeS002G014082P01AtanH1 q11EdgeS002G014082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d6c16bedb666d00 : q11EdgeS002G014082P01AtanH0 = N3.frac (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanH0_exact : hsum (-q11EdgeS002G014082P01AtanDown ^ 2) 0 6 = q11EdgeS002G014082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge8 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (-8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P01AtanH0 = N3.frac (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d6c16bedb666d00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P01AtanH1 = N3.frac (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36a253c966288d8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8121397729353678941161 : Int) * (2457168452221261161049998664721242397159863750694653794728813593294723750553274603309187645699268507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19955642288509244135303191277052347445071706371092905545944530119791256530239948442332293280236561662945000303987993316627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH1) = N3.frac (-19955642288509244135303191277052347445071706371092905545944530119791256530239948442332293280236561662945000303987993316627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19955642288509244135303191277052347445071706371092905545944530119791256530239948442332293280236561662945000303987993316627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH1)) = N3.frac (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P01AtanDown ^ 2)) * q11EdgeS002G014082P01AtanH1)) = q11EdgeS002G014082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P01AtanDown ^ 2) 0 5 q11EdgeS002G014082P01AtanH1 q11EdgeS002G014082P01AtanH0 q11EdgeS002G014082P01AtanH1_exact hBridge33
theorem q11EdgeS002G014082P01AtanP0_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a78887db7c77e32 : q11EdgeS002G014082P01AtanP1 = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanP1_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP1 = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a78887db7c77e32
  have hBridge2 : q11EdgeS002G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge10 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8121397729353678941161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01AtanP0 * (q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8121397729353678941161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8121397729353678941161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P01AtanP0 * (q11EdgeS002G014082P01AtanDown ^ 2)) = q11EdgeS002G014082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01AtanDown ^ 2) 0 q11EdgeS002G014082P01AtanP0 q11EdgeS002G014082P01AtanP1 q11EdgeS002G014082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e0a54d2040aa8c2 : q11EdgeS002G014082P01AtanP2 = N3.frac (65957101078351092140205228840158766100027921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanP2_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP2 = N3.frac (65957101078351092140205228840158766100027921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e0a54d2040aa8c2
  have hBridge2 : q11EdgeS002G014082P01AtanP1 = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a78887db7c77e32
  have hBridge3 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge10 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8121397729353678941161 : Int) * (8121397729353678941161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (65957101078351092140205228840158766100027921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01AtanP1 * (q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (65957101078351092140205228840158766100027921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65957101078351092140205228840158766100027921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (65957101078351092140205228840158766100027921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P01AtanP1 * (q11EdgeS002G014082P01AtanDown ^ 2)) = q11EdgeS002G014082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01AtanDown ^ 2) 1 q11EdgeS002G014082P01AtanP1 q11EdgeS002G014082P01AtanP2 q11EdgeS002G014082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cbfd202032b0f90 : q11EdgeS002G014082P01AtanP3 = N3.frac (535663850932471648443572760664346441697631996955381545511816156281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanP3_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP3 = N3.frac (535663850932471648443572760664346441697631996955381545511816156281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cbfd202032b0f90
  have hBridge2 : q11EdgeS002G014082P01AtanP2 = N3.frac (65957101078351092140205228840158766100027921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e0a54d2040aa8c2
  have hBridge3 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge10 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65957101078351092140205228840158766100027921 : Int) * (8121397729353678941161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (535663850932471648443572760664346441697631996955381545511816156281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01AtanP2 * (q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (535663850932471648443572760664346441697631996955381545511816156281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535663850932471648443572760664346441697631996955381545511816156281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (535663850932471648443572760664346441697631996955381545511816156281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P01AtanP2 * (q11EdgeS002G014082P01AtanDown ^ 2)) = q11EdgeS002G014082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01AtanDown ^ 2) 2 q11EdgeS002G014082P01AtanP2 q11EdgeS002G014082P01AtanP3 q11EdgeS002G014082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd2fb31fe1dc299e : q11EdgeS002G014082P01AtanP4 = N3.frac (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanP4_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP4 = N3.frac (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd2fb31fe1dc299e
  have hBridge2 : q11EdgeS002G014082P01AtanP3 = N3.frac (535663850932471648443572760664346441697631996955381545511816156281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cbfd202032b0f90
  have hBridge3 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge10 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535663850932471648443572760664346441697631996955381545511816156281 : Int) * (8121397729353678941161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01AtanP3 * (q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P01AtanP3 * (q11EdgeS002G014082P01AtanDown ^ 2)) = q11EdgeS002G014082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01AtanDown ^ 2) 3 q11EdgeS002G014082P01AtanP3 q11EdgeS002G014082P01AtanP4 q11EdgeS002G014082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e30cea86f3ad0781 : q11EdgeS002G014082P01AtanP5 = N3.frac (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanP5_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP5 = N3.frac (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e30cea86f3ad0781
  have hBridge2 : q11EdgeS002G014082P01AtanP4 = N3.frac (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd2fb31fe1dc299e
  have hBridge3 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge10 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4350339182659822801642538518239858770520007125174867102052387195063401355816556979582241 : Int) * (8121397729353678941161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01AtanP4 * (q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P01AtanP4 * (q11EdgeS002G014082P01AtanDown ^ 2)) = q11EdgeS002G014082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01AtanDown ^ 2) 4 q11EdgeS002G014082P01AtanP4 q11EdgeS002G014082P01AtanP5 q11EdgeS002G014082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d41bb1280952c9ea : q11EdgeS002G014082P01AtanP6 = N3.frac (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanP6_exact : (q11EdgeS002G014082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P01AtanP6 = N3.frac (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d41bb1280952c9ea
  have hBridge2 : q11EdgeS002G014082P01AtanP5 = N3.frac (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e30cea86f3ad0781
  have hBridge3 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90118797869 : Int) * (90118797869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8121397729353678941161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P01AtanDown ^ 2) = (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanDown) := pow_two q11EdgeS002G014082P01AtanDown
  have hBridge10 : (q11EdgeS002G014082P01AtanDown ^ 2) = N3.frac (8121397729353678941161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35330834759971824436616466091969031650929149150842679811883091188639368615246525352366683107221960292999521801 : Int) * (8121397729353678941161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P01AtanP5 * (q11EdgeS002G014082P01AtanDown ^ 2)) = N3.frac (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P01AtanP5 * (q11EdgeS002G014082P01AtanDown ^ 2)) = q11EdgeS002G014082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P01AtanDown ^ 2) 5 q11EdgeS002G014082P01AtanP5 q11EdgeS002G014082P01AtanP6 q11EdgeS002G014082P01AtanP5_exact hBridge19
def q11EdgeS002G014082P01AtanSeries : QI := ⟨((12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Rat) / (45045 * 2 ^ 520)), ((12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G014082P01AtanShifted : QI := ⟨((12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Rat) / (45045 * 2 ^ 520)), ((12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G014082P01AtanPositive : QI := ⟨((4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G014082P01AtanValue : QI := ⟨((818595510345 : Rat) / 549755813888), ((409297755173 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dde9de8ea8f48ea0 : q11EdgeS002G014082P01AtanSeries.lo = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19cf8bdaf4daeb05 : q11EdgeS002G014082P01AtanSeries.hi = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanSeries_exact : atser q11EdgeS002G014082P01AtanRatio = q11EdgeS002G014082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P01AtanRatio q11EdgeS002G014082P01AtanDown q11EdgeS002G014082P01AtanUp q11EdgeS002G014082P01AtanH0 q11EdgeS002G014082P01AtanP6 q11EdgeS002G014082P01AtanSeries
    q11EdgeS002G014082P01AtanDown_exact q11EdgeS002G014082P01AtanUp_exact q11EdgeS002G014082P01AtanH0_exact q11EdgeS002G014082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01AtanDown = N3.frac (90118797869) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P01AtanUp = N3.frac (45059398935) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G014082P01AtanH0 = N3.frac (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d6c16bedb666d00
  have hBridge7 : q11EdgeS002G014082P01AtanP6 = N3.frac (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d41bb1280952c9ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (90118797869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90118797869 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (90118797869 : Int) * (8927540185282629019022456739713383797107358865782166566412290140293552753758114790949388855835441024262459490581582071231213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (804539189424860053202198534898027179405537780517868169383398939670496332939815876964067164908115290791978911636522303931520044310685097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanH0) = N3.frac (804539189424860053202198534898027179405537780517868169383398939670496332939815876964067164908115290791978911636522303931520044310685097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (90118797869 : Int) * (286935761195805207311764760616258695873050379413459135494002165259670241228974586575971670849864482729270379301362246120257015750961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) = N3.frac (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) / (13 : Rat)) = N3.frac (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((804539189424860053202198534898027179405537780517868169383398939670496332939815876964067164908115290791978911636522303931520044310685097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanH0) - ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) / (13 : Rat))) = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((804539189424860053202198534898027179405537780517868169383398939670496332939815876964067164908115290791978911636522303931520044310685097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25858305864592423208426569327653789288396971626815282609675464592884556366908430913777831817589136765121358762108425694459271468790003601502109 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12644166586838087977336597456530178934015521185344384166604702148329721803950114570744202793059313027586418540501900143580033462400696423522735547969188286575621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanH0) + ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) / (13 : Rat))) = N3.frac (12644166586838087977336597456530178934015521185344384166604702148329721803950114570744202793059313027586418540501900143580033462400696423522735547969188286575621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45059398935 : Int) * 1099511627776 - (90118797869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082P01AtanUp - q11EdgeS002G014082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12644166586838087977336597456530178934015521185344384166604702148329721803950114570744202793059313027586418540501900143580033462400696423522735547969188286575621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanH0) + ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P01AtanUp - q11EdgeS002G014082P01AtanDown)) = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P01AtanSeries.lo = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dde9de8ea8f48ea0
  have hBridge52 : q11EdgeS002G014082P01AtanSeries.hi = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19cf8bdaf4daeb05
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanH0) - ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) / (13 : Rat))) = q11EdgeS002G014082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanH0) + ((q11EdgeS002G014082P01AtanDown * q11EdgeS002G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P01AtanUp - q11EdgeS002G014082P01AtanDown)) = q11EdgeS002G014082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2bac48b8d0ca4127 : q11EdgeS002G014082P01AtanShifted.lo = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c451ecff95797436 : q11EdgeS002G014082P01AtanShifted.hi = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanShifted_exact : atanS q11EdgeS002G014082P01AtanReduced = q11EdgeS002G014082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P01AtanReduced q11EdgeS002G014082P01AtanRatio q11EdgeS002G014082P01AtanIndex q11EdgeS002G014082P01AtanSeries q11EdgeS002G014082P01AtanShifted
    q11EdgeS002G014082P01AtanIndex_exact q11EdgeS002G014082P01AtanRatio_exact q11EdgeS002G014082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01AtanSeries.lo = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dde9de8ea8f48ea0
  have hBridge5 : q11EdgeS002G014082P01AtanSeries.hi = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19cf8bdaf4daeb05
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P01AtanSeries.lo) = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P01AtanSeries.hi) = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P01AtanShifted.lo = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bac48b8d0ca4127
  have hBridge17 : q11EdgeS002G014082P01AtanShifted.hi = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c451ecff95797436
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P01AtanSeries.lo) = q11EdgeS002G014082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P01AtanSeries.hi) = q11EdgeS002G014082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e81603ba89820e0d : q11EdgeS002G014082P01AtanPositive.lo = N3.frac (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bcee4808d7a3caf : q11EdgeS002G014082P01AtanPositive.hi = N3.frac (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P01AtanPositive_exact : atanP q11EdgeS002G014082P01AtanMagnitude = q11EdgeS002G014082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P01AtanMagnitude q11EdgeS002G014082P01AtanReduced q11EdgeS002G014082P01AtanShifted q11EdgeS002G014082P01AtanPositive
    q11EdgeS002G014082P01AtanReduced_exact q11EdgeS002G014082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01AtanMagnitude = N3.frac (79243406375617594823) (6494993178125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt7 : (1 : Int) * 6494993178125000000 < (79243406375617594823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72748413197492594822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P01AtanShifted.lo = N3.frac (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bac48b8d0ca4127
  have hBridge24 : q11EdgeS002G014082P01AtanShifted.hi = N3.frac (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c451ecff95797436
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12644166586978707140785581326592762981231554361586829769941045773820172529196439440719339135417632215998913536342794547692397223729021877587209088780810127553541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P01AtanShifted.hi) = N3.frac (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12644166586837908779276955831037344537890080544584615575591328318421236752980485880768580117633080547211922647784117852563812051010633820771456833244229876960251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P01AtanShifted.lo) = N3.frac (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P01AtanPositive.lo = N3.frac (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e81603ba89820e0d
  have hBridge46 : q11EdgeS002G014082P01AtanPositive.hi = N3.frac (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bcee4808d7a3caf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P01AtanShifted.hi) = q11EdgeS002G014082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P01AtanShifted.lo) = q11EdgeS002G014082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P01AtanValue_exact : atanI q11EdgeS002G014082P01AtanArgument = q11EdgeS002G014082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P01AtanArgument q11EdgeS002G014082P01AtanMagnitude q11EdgeS002G014082P01AtanPositive q11EdgeS002G014082P01AtanValue
    q11EdgeS002G014082P01AtanMagnitude_exact q11EdgeS002G014082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01AtanArgument = N3.frac (79243406375617594823) (6494993178125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6494993178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494993178124999999 rfl
  have hInt7 : (0 : Int) * 6494993178125000000 ≤ (79243406375617594823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79243406375617594823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P01AtanPositive.lo = N3.frac (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e81603ba89820e0d
  have hBridge10 : q11EdgeS002G014082P01AtanPositive.hi = N3.frac (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bcee4808d7a3caf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637191020690 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 574413635100894868633997483256343867355957599356257235980758035565578658418586589506265959991786548018149491724150924836826047237335586574617930286181791680112748749737951232 rfl
  have hInt13 : (4391106257164826071694331630568182326173797894695816201280524189680299559048983340456731353125304004263420540974282331763279111377144213469482104478486467535942982328997561807 : Int) * 1099511627776 < ((1637191020690 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2374583963552739342060885114615640208876015219923939832864739157952228278762384716988072066184620507159084322006367943135377779184852564027125740219087046719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P01AtanPositive.lo) = N3.frac (1637191020690) 1099511627776 := root129_rdn_cert (1637191020690 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637191020692 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 578171707004916160505346363385001340159464027787887312895937230718048904280174945368782636296829668510956256242113571790707619753825485560956975062417139385878453218101428223 rfl
  have hInt17 : (4391106257167511587332333788200187573859609378474555512270466201287208810388540751197551112485139060777333555120947232470542408526515574151806659978711503034459703916387187249 : Int) * 1099511627776 ≤ (1637191020692 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2370825891648718050189536234486982736072508791492309755949559962799758032900796361125555389879577386666277557488405296181496206668362665040786695442851699014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G014082P01AtanPositive.hi) = N3.frac (1637191020692) 1099511627776 := root129_rup_cert (1637191020692 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P01AtanValue.lo = N3.frac (818595510345) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G014082P01AtanValue.hi = N3.frac (409297755173) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637191020690 : Int) * 549755813888 = (818595510345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P01AtanPositive.lo) = q11EdgeS002G014082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637191020692 : Int) * 274877906944 = (409297755173 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P01AtanPositive.hi) = q11EdgeS002G014082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P01 : EV := ⟨⟨((-382756153759 : Rat) / 1099511627776), ((-382756153755 : Rat) / 1099511627776)⟩, ⟨((1551303018731 : Rat) / 2199023255552), ((1551303018733 : Rat) / 2199023255552)⟩, ⟨((818595510345 : Rat) / 549755813888), ((409297755173 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G014082P01AtU_exact : edge q11EdgeS002G014082P01U q11EdgeS002G014082Y = q11EdgeS002G014082P01 := by
  refine q11Edge082_exact q11EdgeS002G014082P01U q11EdgeS002G014082Y q11EdgeS002G014082P01LogArgument q11EdgeS002G014082P01AtanArgument q11EdgeS002G014082P01LogValue q11EdgeS002G014082P01AtanValue q11EdgeS002G014082P01
    q11EdgeS002G014082P01LogArgument_exact q11EdgeS002G014082P01AtanArgument_exact q11EdgeS002G014082P01LogValue_exact q11EdgeS002G014082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P01U = N3.frac (79243406375617594823) (39268433214741822500) := rfl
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
  have hInt18 : (0 : Int) * 39268433214741822500 ≤ (79243406375617594823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79243406375617594823 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P01LogValue.lo = N3.frac (1551303018731) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P01LogValue.hi = N3.frac (1551303018733) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1551303018731 : Int) * (2199023255552 : Int) = (1551303018731 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) = N3.frac (1551303018731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1551303018733 : Int) * (2199023255552 : Int) = (1551303018733 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) = N3.frac (1551303018733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P01AtanValue.lo = N3.frac (818595510345) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G014082P01AtanValue.hi = N3.frac (409297755173) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1551303018731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647720236821 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) - (1 : Rat)) = N3.frac (-647720236821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79243406375617594823 : Int) * (-647720236821 : Int) * (86352197848307851633119723520000 : Int) = (-51327557944117769798887983577683 : Int) * 39268433214741822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) - (1 : Rat))) = N3.frac (-51327557944117769798887983577683) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (818595510345 : Int) * (539701236551924072706998272 : Int) = (132919306383363196630078125 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.lo) = N3.frac (132919306383363196630078125) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51327557944117769798887983577683 : Int) * 539701236551924072706998272 + (132919306383363196630078125 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-30060468922779658338075483577683 : Int) * 86352197848307851633119723520000 * 539701236551924072706998272 := rfl
  have hBridge57 : ((q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.lo)) = N3.frac (-30060468922779658338075483577683) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1551303018733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647720236819 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) - (1 : Rat)) = N3.frac (-647720236819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39268433214741822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79243406375617594823 : Int) * (-647720236819 : Int) * (86352197848307851633119723520000 : Int) = (-51327557943959282986136748388037 : Int) * 39268433214741822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) - (1 : Rat))) = N3.frac (-51327557943959282986136748388037) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (409297755173 : Int) * (269850618275962036353499136 : Int) = (66459653191762785729765625 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.hi) = N3.frac (66459653191762785729765625) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-51327557943959282986136748388037 : Int) * 269850618275962036353499136 + (66459653191762785729765625 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-30060468922595191552611748388037 : Int) * 86352197848307851633119723520000 * 269850618275962036353499136 := rfl
  have hBridge77 : ((q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.hi)) = N3.frac (-30060468922595191552611748388037) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-382756153759 : Int) * 86352197848307851633119723520000 ≤ (-30060468922779658338075483577683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59185631774826284820097235156992 rfl
  have hInt80 : (-30060468922779658338075483577683 : Int) * 1099511627776 < ((-382756153759 : Int)+1) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27166566073481566813022488363007 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.lo))) = N3.frac (-382756153759) 1099511627776 := root129_rdn_cert (-382756153759 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-382756153755 : Int)-1) * 86352197848307851633119723520000 < (-30060468922595191552611748388037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2952413785740383305423585804287 rfl
  have hInt84 : (-30060468922595191552611748388037 : Int) * 1099511627776 ≤ (-382756153755 : Int) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83399784062567468327696137715712 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.hi))) = N3.frac (-382756153755) 1099511627776 := root129_rup_cert (-382756153755 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P01.g.lo = N3.frac (-382756153759) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-382756153759 : Int) * 1099511627776 = (-382756153759 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.lo))) = q11EdgeS002G014082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P01.g.hi = N3.frac (-382756153755) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-382756153755 : Int) * 1099511627776 = (-382756153755 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P01AtanValue.hi))) = q11EdgeS002G014082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P01.l.lo = N3.frac (1551303018731) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1551303018731 : Int) * 2199023255552 = (1551303018731 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.lo) = q11EdgeS002G014082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P01.l.hi = N3.frac (1551303018733) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1551303018733 : Int) * 2199023255552 = (1551303018733 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P01LogValue.hi) = q11EdgeS002G014082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P01.a.lo = N3.frac (818595510345) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818595510345 : Int) * 549755813888 = (818595510345 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G014082P01AtanValue.lo = q11EdgeS002G014082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P01.a.hi = N3.frac (409297755173) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (409297755173 : Int) * 274877906944 = (409297755173 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G014082P01AtanValue.hi = q11EdgeS002G014082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P01_exact : edge (q11EdgeS002G014082X - pinnedEdge 1) q11EdgeS002G014082Y = q11EdgeS002G014082P01 := by
  rw [q11EdgeS002G014082P01U_exact]
  exact q11EdgeS002G014082P01AtU_exact

end Li2Lean.P0.Q11Data
end
