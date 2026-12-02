/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082F02U : Rat := ((25397695573439698549 : Rat) / 5495913327066005000)
def q11EdgeS004G015082F02LogArgument : Rat := ((660741973874794419149574638217992705401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082F02AtanArgument : Rat := ((25397695573439698549 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082F02U_exact : q11EdgeS004G015082X + frequencyEdge 2 = q11EdgeS004G015082F02U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 2 + (5 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (25397695573439698549 : Int) * 5495913327066005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G015082X + frequencyEdge 2) = N3.frac (25397695573439698549) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082F02U = N3.frac (25397695573439698549) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25397695573439698549 : Int) * 5495913327066005000 = (25397695573439698549 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X + frequencyEdge 2) = q11EdgeS004G015082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082F02LogArgument_exact : q11EdgeS004G015082F02U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082F02LogArgument := by
  have hBridge1 : q11EdgeS004G015082F02U = N3.frac (25397695573439698549) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25397695573439698549 : Int) * (25397695573439698549 : Int) * (30205063298621724447301626660025000000 : Int) = (645042940441118458111976981967992705401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082F02U * q11EdgeS004G015082F02U) = N3.frac (645042940441118458111976981967992705401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02U ^ 2) = (q11EdgeS004G015082F02U * q11EdgeS004G015082F02U) := pow_two q11EdgeS004G015082F02U
  have hBridge8 : (q11EdgeS004G015082F02U ^ 2) = N3.frac (645042940441118458111976981967992705401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((645042940441118458111976981967992705401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (660741973874794419149574638217992705401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082F02U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (660741973874794419149574638217992705401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082F02LogArgument = N3.frac (660741973874794419149574638217992705401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (660741973874794419149574638217992705401 : Int) * 30205063298621724447301626660025000000 = (660741973874794419149574638217992705401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082F02U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082F02AtanArgument_exact : q11EdgeS004G015082F02U / q11EdgeS004G015082Y = q11EdgeS004G015082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G015082F02U = N3.frac (25397695573439698549) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25397695573439698549 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (25397695573439698549 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082F02U / q11EdgeS004G015082Y) = N3.frac (25397695573439698549) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082F02AtanArgument = N3.frac (25397695573439698549) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25397695573439698549 : Int) * 3962200579687500000 = (25397695573439698549 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082F02U / q11EdgeS004G015082Y) = q11EdgeS004G015082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082F02LogK : Int := 5
def q11EdgeS004G015082F02LogDown : Rat := ((46976646611 : Rat) / 68719476736)
def q11EdgeS004G015082F02LogUp : Rat := ((751626345777 : Rat) / 1099511627776)
def q11EdgeS004G015082F02LogY : Rat := ((-21742830125 : Rat) / 115696123347)
theorem q11EdgeS004G015082F02LogK_exact : logRed q11EdgeS004G015082F02LogArgument = q11EdgeS004G015082F02LogK := by
  have hBridge1 : q11EdgeS004G015082F02LogArgument = N3.frac (660741973874794419149574638217992705401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11776598418485724060561971648857454601 : Int) * 660741973874794419149574638217992705401 + (-257615513254564334089010722377144080741 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082F02LogArgument.num = (660741973874794419149574638217992705401 : Int) ∧ q11EdgeS004G015082F02LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (11776598418485724060561971648857454601) (-257615513254564334089010722377144080741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 660741973874794419149574638217992705401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (660741973874794419149574638217992705401 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 660741973874794419149574638217992705401 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (483281012777947591156826026560400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (660741973874794419149574638217992705401 : Int) * 1 * (483281012777947591156826026560400000000 : Int) = (660741973874794419149574638217992705401 : Int) * 30205063298621724447301626660025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082F02LogArgument / pow2z (4 : Int)) = N3.frac (660741973874794419149574638217992705401) (483281012777947591156826026560400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (483281012777947591156826026560400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483281012777947591156826026560399999999 rfl
  have hInt41 : (4 : Int) * 483281012777947591156826026560400000000 < (660741973874794419149574638217992705401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49101870512592892821419808412378116202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G015082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (128 : Int) - 124 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G015082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 660741973874794419149574638217992705401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G015082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G015082F02LogDown_exact : rdn (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK) = q11EdgeS004G015082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogArgument = N3.frac (660741973874794419149574638217992705401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966562025555895182313652053120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (660741973874794419149574638217992705401 : Int) * 1 * (966562025555895182313652053120800000000 : Int) = (660741973874794419149574638217992705401 : Int) * 30205063298621724447301626660025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK) = N3.frac (660741973874794419149574638217992705401) (966562025555895182313652053120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (966562025555895182313652053120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751626345776 : Int) * 966562025555895182313652053120800000000 ≤ (660741973874794419149574638217992705401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576256899615638320744718749006736818176 rfl
  have hInt18 : (660741973874794419149574638217992705401 : Int) * 1099511627776 < ((751626345776 : Int)+1) * 966562025555895182313652053120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390305125940256861568933304114063181823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK)) = N3.frac (751626345776) 1099511627776 := root129_rdn_cert (751626345776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F02LogDown = N3.frac (46976646611) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751626345776 : Int) * 68719476736 = (46976646611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK)) = q11EdgeS004G015082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F02LogUp_exact : rup (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK) = q11EdgeS004G015082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogArgument = N3.frac (660741973874794419149574638217992705401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966562025555895182313652053120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (660741973874794419149574638217992705401 : Int) * 1 * (966562025555895182313652053120800000000 : Int) = (660741973874794419149574638217992705401 : Int) * 30205063298621724447301626660025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK) = N3.frac (660741973874794419149574638217992705401) (966562025555895182313652053120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (966562025555895182313652053120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751626345777 : Int)-1) * 966562025555895182313652053120800000000 < (660741973874794419149574638217992705401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576256899615638320744718749006736818175 rfl
  have hInt18 : (660741973874794419149574638217992705401 : Int) * 1099511627776 ≤ (751626345777 : Int) * 966562025555895182313652053120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390305125940256861568933304114063181824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK)) = N3.frac (751626345777) 1099511627776 := root129_rup_cert (751626345777 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F02LogUp = N3.frac (751626345777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751626345777 : Int) * 1099511627776 = (751626345777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082F02LogArgument / pow2z q11EdgeS004G015082F02LogK)) = q11EdgeS004G015082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F02LogY_exact : logCoordinate q11EdgeS004G015082F02LogDown = q11EdgeS004G015082F02LogY := by
  have hBridge1 : q11EdgeS004G015082F02LogDown = N3.frac (46976646611) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46976646611 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21742830125 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082F02LogDown - (1 : Rat)) = N3.frac (-21742830125) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46976646611 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115696123347 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082F02LogDown + (1 : Rat)) = N3.frac (115696123347) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21742830125 : Int) * 68719476736 * (115696123347 : Int) = (-21742830125 : Int) * 68719476736 * (115696123347 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082F02LogDown - (1 : Rat)) / (q11EdgeS004G015082F02LogDown + (1 : Rat))) = N3.frac (-21742830125) (115696123347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082F02LogDown = ((q11EdgeS004G015082F02LogDown - (1 : Rat)) / (q11EdgeS004G015082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082F02LogDown = N3.frac (-21742830125) (115696123347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt23 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21742830125 : Int) * 115696123347 = (-21742830125 : Int) * 115696123347 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082F02LogDown = q11EdgeS004G015082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082F02LogH0 : Rat := ((1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388 : Rat) / 1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513)
def q11EdgeS004G015082F02LogH1 : Rat := ((40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619 : Rat) / 117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857)
def q11EdgeS004G015082F02LogH2 : Rat := ((9022071348905537790837650651852061162516181717692656814571830420448 : Rat) / 43969778515598469875136230371751055098468042215379860196279210305365)
def q11EdgeS004G015082F02LogH3 : Rat := ((96505690714749379237402719904724491179860171 : Rat) / 656971695689915795658771073101969801808958697)
def q11EdgeS004G015082F02LogH4 : Rat := ((5610973277384003368412 : Rat) / 49080507510922207768833)
def q11EdgeS004G015082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F02LogP1 : Rat := ((472750661844607515625 : Rat) / 13385592957524238482409)
def q11EdgeS004G015082F02LogP2 : Rat := ((223493188274514444307935011700234619140625 : Rat) / 179174098824522489725119383573264491402443281)
def q11EdgeS004G015082F02LogP3 : Rat := ((105656552674538179508271989636431062759904189605106353759765625 : Rat) / 2398351555396280175007430747550057550825529575384356010706138743929)
def q11EdgeS004G015082F02LogP4 : Rat := ((49949205205107560696215879057099823904278976841704491160626861686766147613525390625 : Rat) / 32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961)
def q11EdgeS004G015082F02LogP5 : Rat := ((23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625 : Rat) / 429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049)
def q11EdgeS004G015082F02LogP6 : Rat := ((11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625 : Rat) / 5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041)
theorem q11EdgeS004G015082F02LogH6_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 6 0 = q11EdgeS004G015082F02LogH6 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082F02LogH5_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 5 1 = q11EdgeS004G015082F02LogH5 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (472750661844607515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13385592957524238482409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH6)) = q11EdgeS004G015082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 5 0 q11EdgeS004G015082F02LogH6 q11EdgeS004G015082F02LogH5 q11EdgeS004G015082F02LogH6_exact hBridge32
theorem q11EdgeS004G015082F02LogH4_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 4 2 = q11EdgeS004G015082F02LogH4 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH4 = N3.frac (5610973277384003368412) (49080507510922207768833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147241522532766623306499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (472750661844607515625 : Int) * (1 : Int) * (147241522532766623306499 : Int) = (472750661844607515625 : Int) * 13385592957524238482409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH5) = N3.frac (472750661844607515625) (147241522532766623306499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147241522532766623306499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49080507510922207768833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147241522532766623306499 + (472750661844607515625 : Int) * 9) * (49080507510922207768833 : Int) = (5610973277384003368412 : Int) * 9 * 147241522532766623306499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH5)) = N3.frac (5610973277384003368412) (49080507510922207768833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49080507510922207768833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49080507510922207768833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5610973277384003368412 : Int) * 49080507510922207768833 = (5610973277384003368412 : Int) * 49080507510922207768833 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH5)) = q11EdgeS004G015082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 4 1 q11EdgeS004G015082F02LogH5 q11EdgeS004G015082F02LogH4 q11EdgeS004G015082F02LogH5_exact hBridge32
theorem q11EdgeS004G015082F02LogH3_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 3 3 = q11EdgeS004G015082F02LogH3 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH3 = N3.frac (96505690714749379237402719904724491179860171) (656971695689915795658771073101969801808958697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F02LogH4 = N3.frac (5610973277384003368412) (49080507510922207768833) := rfl
  have hInt19 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49080507510922207768833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (656971695689915795658771073101969801808958697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (472750661844607515625 : Int) * (5610973277384003368412 : Int) * (656971695689915795658771073101969801808958697 : Int) = (2652591330475694143292566604443090921437500 : Int) * 13385592957524238482409 * 49080507510922207768833 := rfl
  have hBridge23 : ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH4) = N3.frac (2652591330475694143292566604443090921437500) (656971695689915795658771073101969801808958697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (656971695689915795658771073101969801808958697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (656971695689915795658771073101969801808958697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 656971695689915795658771073101969801808958697 + (2652591330475694143292566604443090921437500 : Int) * 7) * (656971695689915795658771073101969801808958697 : Int) = (96505690714749379237402719904724491179860171 : Int) * 7 * 656971695689915795658771073101969801808958697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH4)) = N3.frac (96505690714749379237402719904724491179860171) (656971695689915795658771073101969801808958697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (656971695689915795658771073101969801808958697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (656971695689915795658771073101969801808958697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96505690714749379237402719904724491179860171 : Int) * 656971695689915795658771073101969801808958697 = (96505690714749379237402719904724491179860171 : Int) * 656971695689915795658771073101969801808958697 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH4)) = q11EdgeS004G015082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 3 2 q11EdgeS004G015082F02LogH4 q11EdgeS004G015082F02LogH3 q11EdgeS004G015082F02LogH4_exact hBridge32
theorem q11EdgeS004G015082F02LogH2_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 2 4 = q11EdgeS004G015082F02LogH2 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH2 = N3.frac (9022071348905537790837650651852061162516181717692656814571830420448) (43969778515598469875136230371751055098468042215379860196279210305365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F02LogH3 = N3.frac (96505690714749379237402719904724491179860171) (656971695689915795658771073101969801808958697) := rfl
  have hInt19 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (656971695689915795658771073101969801808958697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8793955703119693975027246074350211019693608443075972039255842061073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (472750661844607515625 : Int) * (96505690714749379237402719904724491179860171 : Int) * (8793955703119693975027246074350211019693608443075972039255842061073 : Int) = (45623129157168763162080915500370028564514654923336955063197671875 : Int) * 13385592957524238482409 * 656971695689915795658771073101969801808958697 := rfl
  have hBridge23 : ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH3) = N3.frac (45623129157168763162080915500370028564514654923336955063197671875) (8793955703119693975027246074350211019693608443075972039255842061073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8793955703119693975027246074350211019693608443075972039255842061073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43969778515598469875136230371751055098468042215379860196279210305365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8793955703119693975027246074350211019693608443075972039255842061073 + (45623129157168763162080915500370028564514654923336955063197671875 : Int) * 5) * (43969778515598469875136230371751055098468042215379860196279210305365 : Int) = (9022071348905537790837650651852061162516181717692656814571830420448 : Int) * 5 * 8793955703119693975027246074350211019693608443075972039255842061073 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH3)) = N3.frac (9022071348905537790837650651852061162516181717692656814571830420448) (43969778515598469875136230371751055098468042215379860196279210305365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43969778515598469875136230371751055098468042215379860196279210305365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43969778515598469875136230371751055098468042215379860196279210305365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9022071348905537790837650651852061162516181717692656814571830420448 : Int) * 43969778515598469875136230371751055098468042215379860196279210305365 = (9022071348905537790837650651852061162516181717692656814571830420448 : Int) * 43969778515598469875136230371751055098468042215379860196279210305365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH3)) = q11EdgeS004G015082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 2 3 q11EdgeS004G015082F02LogH3 q11EdgeS004G015082F02LogH2 q11EdgeS004G015082F02LogH3_exact hBridge32
theorem q11EdgeS004G015082F02LogH1_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 1 5 = q11EdgeS004G015082F02LogH1 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH1 = N3.frac (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619) (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F02LogH2 = N3.frac (9022071348905537790837650651852061162516181717692656814571830420448) (43969778515598469875136230371751055098468042215379860196279210305365) := rfl
  have hInt19 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43969778515598469875136230371751055098468042215379860196279210305365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (472750661844607515625 : Int) * (9022071348905537790837650651852061162516181717692656814571830420448 : Int) * (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) = (853038040280872776993915585134816358712876902748732103675285448541587981130276895900000 : Int) * 13385592957524238482409 * 43969778515598469875136230371751055098468042215379860196279210305365 := rfl
  have hBridge23 : ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH2) = N3.frac (853038040280872776993915585134816358712876902748732103675285448541587981130276895900000) (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 + (853038040280872776993915585134816358712876902748732103675285448541587981130276895900000 : Int) * 3) * (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) = (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619 : Int) * 3 * 117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH2)) = N3.frac (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619) (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619 : Int) * 117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 = (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619 : Int) * 117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH2)) = q11EdgeS004G015082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 1 4 q11EdgeS004G015082F02LogH2 q11EdgeS004G015082F02LogH1 q11EdgeS004G015082F02LogH2_exact hBridge32
theorem q11EdgeS004G015082F02LogH0_exact : hsum (q11EdgeS004G015082F02LogY ^ 2) 0 6 = q11EdgeS004G015082F02LogH0 := by
  have hBridge1 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt2 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge6 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge8 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F02LogH0 = N3.frac (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388) (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F02LogH1 = N3.frac (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619) (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857) := rfl
  have hInt19 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (472750661844607515625 : Int) * (40090475216433902307759074869227105426419047195850916252657666735059958740678710300621619 : Int) * (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) = (18952798692233962051580400473355949035802568702946464808166820139754434073996784720626028226477281516755296875 : Int) * 13385592957524238482409 * 117712311528459088592295477852276867203118510879306552446947143859555112278645300214164857 := rfl
  have hBridge23 : ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH1) = N3.frac (18952798692233962051580400473355949035802568702946464808166820139754434073996784720626028226477281516755296875) (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 + (18952798692233962051580400473355949035802568702946464808166820139754434073996784720626028226477281516755296875 : Int) * 1) * (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) = (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388 : Int) * 1 * 1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH1)) = N3.frac (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388) (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388 : Int) * 1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 = (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388 : Int) * 1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F02LogY ^ 2) * q11EdgeS004G015082F02LogH1)) = q11EdgeS004G015082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 0 5 q11EdgeS004G015082F02LogH1 q11EdgeS004G015082F02LogH0 q11EdgeS004G015082F02LogH1_exact hBridge32
theorem q11EdgeS004G015082F02LogP0_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F02LogP0 := by
  have hBridge1 : q11EdgeS004G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082F02LogP1_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F02LogP1 := by
  have hBridge1 : q11EdgeS004G015082F02LogP1 = N3.frac (472750661844607515625) (13385592957524238482409) := rfl
  have hBridge2 : q11EdgeS004G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt4 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge8 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge10 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (472750661844607515625 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 1 * 13385592957524238482409 := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogP0 * (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472750661844607515625 : Int) * 13385592957524238482409 = (472750661844607515625 : Int) * 13385592957524238482409 := rfl
  have hBridge19 : (q11EdgeS004G015082F02LogP0 * (q11EdgeS004G015082F02LogY ^ 2)) = q11EdgeS004G015082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 0 q11EdgeS004G015082F02LogP0 q11EdgeS004G015082F02LogP1 q11EdgeS004G015082F02LogP0_exact hBridge19
theorem q11EdgeS004G015082F02LogP2_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F02LogP2 := by
  have hBridge1 : q11EdgeS004G015082F02LogP2 = N3.frac (223493188274514444307935011700234619140625) (179174098824522489725119383573264491402443281) := rfl
  have hBridge2 : q11EdgeS004G015082F02LogP1 = N3.frac (472750661844607515625) (13385592957524238482409) := rfl
  have hBridge3 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt4 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge8 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge10 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge9.trans hBridge8
  have hInt11 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179174098824522489725119383573264491402443281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472750661844607515625 : Int) * (472750661844607515625 : Int) * (179174098824522489725119383573264491402443281 : Int) = (223493188274514444307935011700234619140625 : Int) * 13385592957524238482409 * 13385592957524238482409 := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogP1 * (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (223493188274514444307935011700234619140625) (179174098824522489725119383573264491402443281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179174098824522489725119383573264491402443281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179174098824522489725119383573264491402443281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223493188274514444307935011700234619140625 : Int) * 179174098824522489725119383573264491402443281 = (223493188274514444307935011700234619140625 : Int) * 179174098824522489725119383573264491402443281 := rfl
  have hBridge19 : (q11EdgeS004G015082F02LogP1 * (q11EdgeS004G015082F02LogY ^ 2)) = q11EdgeS004G015082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 1 q11EdgeS004G015082F02LogP1 q11EdgeS004G015082F02LogP2 q11EdgeS004G015082F02LogP1_exact hBridge19
theorem q11EdgeS004G015082F02LogP3_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F02LogP3 := by
  have hBridge1 : q11EdgeS004G015082F02LogP3 = N3.frac (105656552674538179508271989636431062759904189605106353759765625) (2398351555396280175007430747550057550825529575384356010706138743929) := rfl
  have hBridge2 : q11EdgeS004G015082F02LogP2 = N3.frac (223493188274514444307935011700234619140625) (179174098824522489725119383573264491402443281) := rfl
  have hBridge3 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt4 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge8 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge10 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge9.trans hBridge8
  have hInt11 : (179174098824522489725119383573264491402443281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2398351555396280175007430747550057550825529575384356010706138743929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223493188274514444307935011700234619140625 : Int) * (472750661844607515625 : Int) * (2398351555396280175007430747550057550825529575384356010706138743929 : Int) = (105656552674538179508271989636431062759904189605106353759765625 : Int) * 179174098824522489725119383573264491402443281 * 13385592957524238482409 := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogP2 * (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (105656552674538179508271989636431062759904189605106353759765625) (2398351555396280175007430747550057550825529575384356010706138743929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2398351555396280175007430747550057550825529575384356010706138743929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2398351555396280175007430747550057550825529575384356010706138743929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105656552674538179508271989636431062759904189605106353759765625 : Int) * 2398351555396280175007430747550057550825529575384356010706138743929 = (105656552674538179508271989636431062759904189605106353759765625 : Int) * 2398351555396280175007430747550057550825529575384356010706138743929 := rfl
  have hBridge19 : (q11EdgeS004G015082F02LogP2 * (q11EdgeS004G015082F02LogY ^ 2)) = q11EdgeS004G015082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 2 q11EdgeS004G015082F02LogP2 q11EdgeS004G015082F02LogP3 q11EdgeS004G015082F02LogP2_exact hBridge19
theorem q11EdgeS004G015082F02LogP4_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F02LogP4 := by
  have hBridge1 : q11EdgeS004G015082F02LogP4 = N3.frac (49949205205107560696215879057099823904278976841704491160626861686766147613525390625) (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961) := rfl
  have hBridge2 : q11EdgeS004G015082F02LogP3 = N3.frac (105656552674538179508271989636431062759904189605106353759765625) (2398351555396280175007430747550057550825529575384356010706138743929) := rfl
  have hBridge3 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt4 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge8 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge10 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge9.trans hBridge8
  have hInt11 : (2398351555396280175007430747550057550825529575384356010706138743929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105656552674538179508271989636431062759904189605106353759765625 : Int) * (472750661844607515625 : Int) * (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 : Int) = (49949205205107560696215879057099823904278976841704491160626861686766147613525390625 : Int) * 2398351555396280175007430747550057550825529575384356010706138743929 * 13385592957524238482409 := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogP3 * (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (49949205205107560696215879057099823904278976841704491160626861686766147613525390625) (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49949205205107560696215879057099823904278976841704491160626861686766147613525390625 : Int) * 32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 = (49949205205107560696215879057099823904278976841704491160626861686766147613525390625 : Int) * 32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 := rfl
  have hBridge19 : (q11EdgeS004G015082F02LogP3 * (q11EdgeS004G015082F02LogY ^ 2)) = q11EdgeS004G015082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 3 q11EdgeS004G015082F02LogP3 q11EdgeS004G015082F02LogP4 q11EdgeS004G015082F02LogP3_exact hBridge19
theorem q11EdgeS004G015082F02LogP5_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F02LogP5 := by
  have hBridge1 : q11EdgeS004G015082F02LogP5 = N3.frac (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625) (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049) := rfl
  have hBridge2 : q11EdgeS004G015082F02LogP4 = N3.frac (49949205205107560696215879057099823904278976841704491160626861686766147613525390625) (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961) := rfl
  have hBridge3 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt4 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge8 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge10 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge9.trans hBridge8
  have hInt11 : (32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49949205205107560696215879057099823904278976841704491160626861686766147613525390625 : Int) * (472750661844607515625 : Int) * (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 : Int) = (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625 : Int) * 32103357689579751434262403050620963782668684785265423394621948325333212439630536422044961 * 13385592957524238482409 := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogP4 * (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625) (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625 : Int) * 429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 = (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625 : Int) * 429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 := rfl
  have hBridge19 : (q11EdgeS004G015082F02LogP4 * (q11EdgeS004G015082F02LogY ^ 2)) = q11EdgeS004G015082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 4 q11EdgeS004G015082F02LogP4 q11EdgeS004G015082F02LogP5 q11EdgeS004G015082F02LogP4_exact hBridge19
theorem q11EdgeS004G015082F02LogP6_exact : (q11EdgeS004G015082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F02LogP6 := by
  have hBridge1 : q11EdgeS004G015082F02LogP6 = N3.frac (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625) (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041) := rfl
  have hBridge2 : q11EdgeS004G015082F02LogP5 = N3.frac (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625) (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049) := rfl
  have hBridge3 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hInt4 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge8 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge10 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge9.trans hBridge8
  have hInt11 : (429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23613519819326714010962892423474787442824036815737545000043945206356097703617753834463655948638916015625 : Int) * (472750661844607515625 : Int) * (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 : Int) = (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625 : Int) * 429722478602520328603692060169160450587385051784609092174550116785855648432458798311653722441487128087005591049 * 13385592957524238482409 := rfl
  have hBridge15 : (q11EdgeS004G015082F02LogP5 * (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625) (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625 : Int) * 5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 = (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625 : Int) * 5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 := rfl
  have hBridge19 : (q11EdgeS004G015082F02LogP5 * (q11EdgeS004G015082F02LogY ^ 2)) = q11EdgeS004G015082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02LogY ^ 2) 5 q11EdgeS004G015082F02LogP5 q11EdgeS004G015082F02LogP6 q11EdgeS004G015082F02LogP5_exact hBridge19
def q11EdgeS004G015082F02LogPositive : QI := ⟨((3392382419031 : Rat) / 1099511627776), ((424047802587 : Rat) / 137438953472)⟩
theorem q11EdgeS004G015082F02LogPositive_exact : logPos q11EdgeS004G015082F02LogArgument q11EdgeS004G015082F02LogK = q11EdgeS004G015082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082F02LogArgument q11EdgeS004G015082F02LogK q11EdgeS004G015082F02LogDown q11EdgeS004G015082F02LogUp q11EdgeS004G015082F02LogY q11EdgeS004G015082F02LogH0 q11EdgeS004G015082F02LogP6 q11EdgeS004G015082F02LogPositive
    q11EdgeS004G015082F02LogDown_exact q11EdgeS004G015082F02LogUp_exact q11EdgeS004G015082F02LogY_exact q11EdgeS004G015082F02LogH0_exact q11EdgeS004G015082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F02LogDown = N3.frac (46976646611) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G015082F02LogUp = N3.frac (751626345777) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082F02LogY = N3.frac (-21742830125) (115696123347) := rfl
  have hBridge7 : q11EdgeS004G015082F02LogH0 = N3.frac (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388) (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513) := rfl
  have hBridge8 : q11EdgeS004G015082F02LogP6 = N3.frac (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625) (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46976646611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46976646610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115696123347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115696123346 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21742830125 : Int) * 1 < (0 : Int) * 115696123347 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21742830124 rfl
  have hBridge16 : q11EdgeS004G015082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082F02LogY) = N3.frac (21742830125) (115696123347) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21742830125) (115696123347))
  have hInt18 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21742830125 : Int) * (1594601886901475166931784621093610934522881091913179802781517248354558478326345711863356343845263417835775797388 : Int) * (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) = (-34671157943903237166503810479525874272173501507042779700459532020730600763628229125067154196568651779880168310193702713500 : Int) * 115696123347 * 1575649088209241204880204220620254985487078523210233337973350428214804044252348927142730315618786136319020500513 := rfl
  have hBridge22 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0) = N3.frac (-34671157943903237166503810479525874272173501507042779700459532020730600763628229125067154196568651779880168310193702713500) (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-34671157943903237166503810479525874272173501507042779700459532020730600763628229125067154196568651779880168310193702713500 : Int) * (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) = (-69342315887806474333007620959051748544347003014085559400919064041461201527256458250134308393137303559760336620387405427000 : Int) * 1 * 182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) = N3.frac (-69342315887806474333007620959051748544347003014085559400919064041461201527256458250134308393137303559760336620387405427000) (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (665494535346876961357324139243875336567631144356965178893302211791730009118914766763075253979628468252543681968114919651428325753146005973936227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21742830125 : Int) * (11163307123067460933403903420663845264284738763236816070261643909876383667329926857100336570964795551844872534275054931640625 : Int) * (665494535346876961357324139243875336567631144356965178893302211791730009118914766763075253979628468252543681968114919651428325753146005973936227 : Int) = (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * 115696123347 * 5752090183271756373046525316986905875602891252654697117397117205517166195832319262843928398298924105199419841094556252257625834357041 := rfl
  have hBridge32 : ((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) = N3.frac (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125) (665494535346876961357324139243875336567631144356965178893302211791730009118914766763075253979628468252543681968114919651428325753146005973936227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115696123347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21742830125 : Int) * (-21742830125 : Int) * (13385592957524238482409 : Int) = (472750661844607515625 : Int) * 115696123347 * 115696123347 := rfl
  have hBridge37 : (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) = N3.frac (472750661844607515625) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082F02LogY ^ 2) = (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogY) := pow_two q11EdgeS004G015082F02LogY
  have hBridge39 : (q11EdgeS004G015082F02LogY ^ 2) = N3.frac (472750661844607515625) (13385592957524238482409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13385592957524238482409 - (472750661844607515625 : Int) * 1) * (13385592957524238482409 : Int) = (12912842295679630966784 : Int) * 1 * 13385592957524238482409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2)) = N3.frac (12912842295679630966784) (13385592957524238482409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (665494535346876961357324139243875336567631144356965178893302211791730009118914766763075253979628468252543681968114919651428325753146005973936227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13385592957524238482409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (641990684375347377084115167764127759908708721392055468149128528041877189640975542284656418823038185762371811583078460432072898922656978385764352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12912842295679630966784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * 13385592957524238482409 * (641990684375347377084115167764127759908708721392055468149128528041877189640975542284656418823038185762371811583078460432072898922656978385764352 : Int) = (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * 665494535346876961357324139243875336567631144356965178893302211791730009118914766763075253979628468252543681968114919651428325753146005973936227 * (12912842295679630966784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))) = N3.frac (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125) (641990684375347377084115167764127759908708721392055468149128528041877189640975542284656418823038185762371811583078460432072898922656978385764352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (641990684375347377084115167764127759908708721392055468149128528041877189640975542284656418823038185762371811583078460432072898922656978385764352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * (320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 : Int) = (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * 1 * 641990684375347377084115167764127759908708721392055468149128528041877189640975542284656418823038185762371811583078460432072898922656978385764352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2)))) = N3.frac (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125) (320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G015082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G015082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751626345777 : Int) * 68719476736 - (46976646611 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G015082F02LogUp - q11EdgeS004G015082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751626345776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46976646611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (751626345776 : Int) = (1 : Int) * 1099511627776 * (46976646611 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082F02LogUp - q11EdgeS004G015082F02LogDown) / q11EdgeS004G015082F02LogDown) = N3.frac (1) (751626345776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-69342315887806474333007620959051748544347003014085559400919064041461201527256458250134308393137303559760336620387405427000 : Int) * 320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 - (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * 182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011) * (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) = (-1343109586884608447102587231748937609999387662640701915955705280674859746245478932196217558154370510660641796346831608084822313220715633667261375 : Int) * 182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 * 320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) = N3.frac (-1343109586884608447102587231748937609999387662640701915955705280674859746245478932196217558154370510660641796346831608084822313220715633667261375) (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1343109586884608447102587231748937609999387662640701915955705280674859746245478932196217558154370510660641796346831608084822313220715633667261375 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936) * (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 : Int) = (1038954383438085573441259119665895535633060867287714075250901970853784403260676254629667205644760696646619564227219801379484111068082155189529584627218979348081 : Int) * 3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogK : Rat) * L2.lo)) = N3.frac (1038954383438085573441259119665895535633060867287714075250901970853784403260676254629667205644760696646619564227219801379484111068082155189529584627218979348081) (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-69342315887806474333007620959051748544347003014085559400919064041461201527256458250134308393137303559760336620387405427000 : Int) * 320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 + (242721890410058271990075010087400402310628804559060686961568987835683019828079111982607768142812557039118693865020759403705596923828125 : Int) * 182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011) * (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) = (-1343109581544726858081305247967287388076578811806868215656370167520342013860452495978477094536999611518765541486220343054365606339192501343042625 : Int) * 182296491261044453785095005867431021647504731696005758682816290141595237715254207869188442870187321457978952369573724777011 * 320995342187673688542057583882063879954354360696027734074564264020938594820487771142328209411519092881185905791539230216036449461328489192882176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) = N3.frac (-1343109581544726858081305247967287388076578811806868215656370167520342013860452495978477094536999611518765541486220343054365606339192501343042625) (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751626345776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1343109581544726858081305247967287388076578811806868215656370167520342013860452495978477094536999611518765541486220343054365606339192501343042625 : Int) * 751626345776 + (1 : Int) * 3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936) * (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) = (-1343109581540029113272454833600432389301857545709796810480532571436119829840447303446938919038252310269633827971885191222263641218923498517249089 : Int) * 3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 * 751626345776 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogUp - q11EdgeS004G015082F02LogDown) / q11EdgeS004G015082F02LogDown)) = N3.frac (-1343109581540029113272454833600432389301857545709796810480532571436119829840447303446938919038252310269633827971885191222263641218923498517249089) (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1343109581540029113272454833600432389301857545709796810480532571436119829840447303446938919038252310269633827971885191222263641218923498517249089 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936) * (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 : Int) = (1038954383947784377709885060176533512619692573911212860162311558625869730578785067273713060387883276965436323326472499035259552888257973900991061021907878093199 : Int) * 3530948764064410573962633422702702679497897967656305074820206904230324543025365482565610303526710021693044963706931532376400944074613381121703936 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogUp - q11EdgeS004G015082F02LogDown) / q11EdgeS004G015082F02LogDown)) + ((q11EdgeS004G015082F02LogK : Rat) * L2.hi)) = N3.frac (1038954383947784377709885060176533512619692573911212860162311558625869730578785067273713060387883276965436323326472499035259552888257973900991061021907878093199) (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3392382419031 : Int) * 336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 ≤ (1038954383438085573441259119665895535633060867287714075250901970853784403260676254629667205644760696646619564227219801379484111068082155189529584627218979348081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173714985363275508733465069733146446196999135910216898609131373062777829692295859884706820115382667053294223983322490156151998343319983301086139009867611897856 rfl
  have hInt115 : (1038954383438085573441259119665895535633060867287714075250901970853784403260676254629667205644760696646619564227219801379484111068082155189529584627218979348081 : Int) * 1099511627776 < ((3392382419031 : Int)+1) * 336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163022529520186498213349793729559421522450667218626892858554984838826302294833874399275485747684008294324352420002736854231697647682421972513860990132388102143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogK : Rat) * L2.lo))) = N3.frac (3392382419031) 1099511627776 := root129_rdn_cert (3392382419031 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3392382420696 : Int)-1) * 336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 < (1038954383947784377709885060176533512619692573911212860162311558625869730578785067273713060387883276965436323326472499035259552888257973900991061021907878093199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262252176160220966944034988605637702048556499816211702317715358293083355253886234334108491415950728104176233510980108104780579267804386671277039371403525095423 rfl
  have hInt119 : (1038954383947784377709885060176533512619692573911212860162311558625869730578785067273713060387883276965436323326472499035259552888257973900991061021907878093199 : Int) * 1099511627776 ≤ (3392382420696 : Int) * 336737514883462006946814863462705867719449803128843791467686357901604131987129734283982305863066675347618576403325227010383695991002405273600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74485338723241040002779874857068165670893303312632089149970999608520776733243499949873814447115947243442342892345118905603116723198018602322960628596474904576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogUp - q11EdgeS004G015082F02LogDown) / q11EdgeS004G015082F02LogDown)) + ((q11EdgeS004G015082F02LogK : Rat) * L2.hi))) = N3.frac (3392382420696) 1099511627776 := root129_rup_cert (3392382420696 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082F02LogPositive.lo = N3.frac (3392382419031) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G015082F02LogPositive.hi = N3.frac (424047802587) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3392382419031 : Int) * 1099511627776 = (3392382419031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogK : Rat) * L2.lo))) = q11EdgeS004G015082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3392382420696 : Int) * 137438953472 = (424047802587 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082F02LogY * q11EdgeS004G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082F02LogY) * q11EdgeS004G015082F02LogP6) / ((1 : Rat) - (q11EdgeS004G015082F02LogY ^ 2))))) + ((q11EdgeS004G015082F02LogUp - q11EdgeS004G015082F02LogDown) / q11EdgeS004G015082F02LogDown)) + ((q11EdgeS004G015082F02LogK : Rat) * L2.hi))) = q11EdgeS004G015082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082F02LogValue : QI := ⟨((3392382419031 : Rat) / 1099511627776), ((424047802587 : Rat) / 137438953472)⟩
theorem q11EdgeS004G015082F02LogValue_exact : logI q11EdgeS004G015082F02LogArgument = q11EdgeS004G015082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082F02LogArgument q11EdgeS004G015082F02LogK q11EdgeS004G015082F02LogPositive q11EdgeS004G015082F02LogValue q11EdgeS004G015082F02LogK_exact q11EdgeS004G015082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F02LogArgument = N3.frac (660741973874794419149574638217992705401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (660741973874794419149574638217992705401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660741973874794419149574638217992705400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F02LogPositive.lo = N3.frac (3392382419031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082F02LogPositive.hi = N3.frac (424047802587) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G015082F02LogValue.lo = N3.frac (3392382419031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082F02LogValue.hi = N3.frac (424047802587) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3392382419031 : Int) * 1099511627776 = (3392382419031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082F02LogPositive.lo = q11EdgeS004G015082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (424047802587 : Int) * 137438953472 = (424047802587 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G015082F02LogPositive.hi = q11EdgeS004G015082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082F02AtanMagnitude : Rat := ((25397695573439698549 : Rat) / 3962200579687500000)
def q11EdgeS004G015082F02AtanReduced : Rat := ((3962200579687500000 : Rat) / 25397695573439698549)
def q11EdgeS004G015082F02AtanRatio : Rat := ((-9548893254689698549 : Rat) / 105552982873446294196)
def q11EdgeS004G015082F02AtanDown : Rat := ((-99467763773 : Rat) / 1099511627776)
def q11EdgeS004G015082F02AtanUp : Rat := ((-24866940943 : Rat) / 274877906944)
def q11EdgeS004G015082F02AtanIndex : Nat := 1
theorem q11EdgeS004G015082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082F02AtanArgument = q11EdgeS004G015082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082F02AtanArgument = N3.frac (25397695573439698549) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (25397695573439698549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25397695573439698549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082F02AtanMagnitude = N3.frac (25397695573439698549) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25397695573439698549 : Int) * 3962200579687500000 = (25397695573439698549 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082F02AtanArgument = q11EdgeS004G015082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082F02AtanMagnitude = q11EdgeS004G015082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G015082F02AtanMagnitude = N3.frac (25397695573439698549) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (25397695573439698549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21435494993752198548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (25397695573439698549 : Int) = (3962200579687500000 : Int) * 1 * (25397695573439698549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082F02AtanMagnitude) = N3.frac (3962200579687500000) (25397695573439698549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082F02AtanReduced = N3.frac (3962200579687500000) (25397695573439698549) := rfl
  have hInt14 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 25397695573439698549 = (3962200579687500000 : Int) * 25397695573439698549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082F02AtanMagnitude) = q11EdgeS004G015082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082F02AtanIndex_exact : atIdx q11EdgeS004G015082F02AtanReduced = q11EdgeS004G015082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G015082F02AtanReduced = N3.frac (3962200579687500000) (25397695573439698549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (25397695573439698549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25397695573439698548 rfl
  have hInt12 : (1 : Int) * 25397695573439698549 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6299909064060301451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (25397695573439698549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25397695573439698548 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3962200579687500000 : Int) * 8 < (3 : Int) * 25397695573439698549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44495482082819095646 rfl
  have hBridge25 : q11EdgeS004G015082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G015082F02AtanIndex]
theorem q11EdgeS004G015082F02AtanRatio_exact : (q11EdgeS004G015082F02AtanReduced - (q11EdgeS004G015082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082F02AtanReduced * ((q11EdgeS004G015082F02AtanIndex : Rat) / 4)) = q11EdgeS004G015082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G015082F02AtanReduced = N3.frac (3962200579687500000) (25397695573439698549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G015082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G015082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101590782293758794196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 4 - (1 : Int) * 25397695573439698549) * (101590782293758794196 : Int) = (-9548893254689698549 : Int) * 25397695573439698549 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082F02AtanReduced - ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9548893254689698549) (101590782293758794196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (1 : Int) * (25397695573439698549 : Int) = (990550144921875000 : Int) * 25397695573439698549 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082F02AtanReduced * ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (990550144921875000) (25397695573439698549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 25397695573439698549 + (990550144921875000 : Int) * 1) * (25397695573439698549 : Int) = (26388245718361573549 : Int) * 1 * 25397695573439698549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082F02AtanReduced * ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26388245718361573549) (25397695573439698549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (101590782293758794196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25397695573439698549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105552982873446294196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26388245718361573549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9548893254689698549 : Int) * 25397695573439698549 * (105552982873446294196 : Int) = (-9548893254689698549 : Int) * 101590782293758794196 * (26388245718361573549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F02AtanReduced - ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F02AtanReduced * ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9548893254689698549) (105552982873446294196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082F02AtanRatio = N3.frac (-9548893254689698549) (105552982873446294196) := rfl
  have hInt35 : (105552982873446294196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (105552982873446294196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9548893254689698549 : Int) * 105552982873446294196 = (-9548893254689698549 : Int) * 105552982873446294196 := rfl
  have hBridge38 : ((q11EdgeS004G015082F02AtanReduced - ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F02AtanReduced * ((q11EdgeS004G015082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082F02AtanDown_exact : rdn q11EdgeS004G015082F02AtanRatio = q11EdgeS004G015082F02AtanDown := by
  have hBridge1 : q11EdgeS004G015082F02AtanRatio = N3.frac (-9548893254689698549) (105552982873446294196) := rfl
  have hInt2 : 0 < (105552982873446294196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99467763773 : Int) * 105552982873446294196 ≤ (-9548893254689698549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68333748100253664484 rfl
  have hInt4 : (-9548893254689698549 : Int) * 1099511627776 < ((-99467763773 : Int)+1) * 105552982873446294196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37219234773192629711 rfl
  have hBridge5 : (rdn q11EdgeS004G015082F02AtanRatio) = N3.frac (-99467763773) 1099511627776 := root129_rdn_cert (-99467763773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99467763773 : Int) * 1099511627776 = (-99467763773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082F02AtanRatio) = q11EdgeS004G015082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082F02AtanUp_exact : rup q11EdgeS004G015082F02AtanRatio = q11EdgeS004G015082F02AtanUp := by
  have hBridge1 : q11EdgeS004G015082F02AtanRatio = N3.frac (-9548893254689698549) (105552982873446294196) := rfl
  have hInt2 : 0 < (105552982873446294196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99467763772 : Int)-1) * 105552982873446294196 < (-9548893254689698549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68333748100253664483 rfl
  have hInt4 : (-9548893254689698549 : Int) * 1099511627776 ≤ (-99467763772 : Int) * 105552982873446294196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37219234773192629712 rfl
  have hBridge5 : (rup q11EdgeS004G015082F02AtanRatio) = N3.frac (-99467763772) 1099511627776 := root129_rup_cert (-99467763772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F02AtanUp = N3.frac (-24866940943) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99467763772 : Int) * 274877906944 = (-24866940943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082F02AtanRatio) = q11EdgeS004G015082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082F02AtanH0 : Rat := ((1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G015082F02AtanH1 : Rat := ((350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G015082F02AtanH2 : Rat := ((173901805995027077625226126545196179024023274777462684613493039550856340059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G015082F02AtanH3 : Rat := ((143773838674175805381446796584314517282486134607599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G015082F02AtanH4 : Rat := ((13209139491490908941008175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G015082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F02AtanP1 : Rat := ((9893836030001331195529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082F02AtanP2 : Rat := ((97887991388552502160575591991821536429589841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082F02AtanP3 : Rat := ((968487736104520783479434869179921303525159568041632210619643020889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082F02AtanP4 : Rat := ((9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082F02AtanP5 : Rat := ((94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082F02AtanP6 : Rat := ((937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082F02AtanH6_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 6 0 = q11EdgeS004G015082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082F02AtanH5_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 5 1 = q11EdgeS004G015082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9893836030001331195529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH6)) = q11EdgeS004G015082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F02AtanDown ^ 2) 5 0 q11EdgeS004G015082F02AtanH6 q11EdgeS004G015082F02AtanH5 q11EdgeS004G015082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9a1e4cd5e396771 : q11EdgeS004G015082F02AtanH4 = N3.frac (13209139491490908941008175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanH4_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 4 2 = q11EdgeS004G015082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH4 = N3.frac (13209139491490908941008175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9a1e4cd5e396771
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9893836030001331195529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9893836030001331195529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH5) = N3.frac (-9893836030001331195529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9893836030001331195529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209139491490908941008175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH5)) = N3.frac (13209139491490908941008175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209139491490908941008175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209139491490908941008175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH5)) = q11EdgeS004G015082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F02AtanDown ^ 2) 4 1 q11EdgeS004G015082F02AtanH5 q11EdgeS004G015082F02AtanH4 q11EdgeS004G015082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39ebe3ef5b47491b : q11EdgeS004G015082F02AtanH3 = N3.frac (143773838674175805381446796584314517282486134607599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanH3_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 3 3 = q11EdgeS004G015082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH3 = N3.frac (143773838674175805381446796584314517282486134607599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39ebe3ef5b47491b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F02AtanH4 = N3.frac (13209139491490908941008175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9a1e4cd5e396771
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9893836030001331195529 : Int) * (13209139491490908941008175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-130689060226226217245428836371071666207312449575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH4) = N3.frac (-130689060226226217245428836371071666207312449575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-130689060226226217245428836371071666207312449575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143773838674175805381446796584314517282486134607599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH4)) = N3.frac (143773838674175805381446796584314517282486134607599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143773838674175805381446796584314517282486134607599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143773838674175805381446796584314517282486134607599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH4)) = q11EdgeS004G015082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F02AtanDown ^ 2) 3 2 q11EdgeS004G015082F02AtanH4 q11EdgeS004G015082F02AtanH3 q11EdgeS004G015082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_32cd75a23019a2b5 : q11EdgeS004G015082F02AtanH2 = N3.frac (173901805995027077625226126545196179024023274777462684613493039550856340059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanH2_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 2 4 = q11EdgeS004G015082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH2 = N3.frac (173901805995027077625226126545196179024023274777462684613493039550856340059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32cd75a23019a2b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F02AtanH3 = N3.frac (143773838674175805381446796584314517282486134607599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39ebe3ef5b47491b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9893836030001331195529 : Int) * (143773838674175805381446796584314517282486134607599 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-203210683606594200704065205670550808579526202644718448109194875422603553 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH3) = N3.frac (-203210683606594200704065205670550808579526202644718448109194875422603553) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-203210683606594200704065205670550808579526202644718448109194875422603553 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173901805995027077625226126545196179024023274777462684613493039550856340059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH3)) = N3.frac (173901805995027077625226126545196179024023274777462684613493039550856340059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173901805995027077625226126545196179024023274777462684613493039550856340059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173901805995027077625226126545196179024023274777462684613493039550856340059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH3)) = q11EdgeS004G015082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F02AtanDown ^ 2) 2 3 q11EdgeS004G015082F02AtanH3 q11EdgeS004G015082F02AtanH2 q11EdgeS004G015082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23760f875ad96c4b : q11EdgeS004G015082F02AtanH1 = N3.frac (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanH1_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 1 5 = q11EdgeS004G015082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH1 = N3.frac (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23760f875ad96c4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F02AtanH2 = N3.frac (173901805995027077625226126545196179024023274777462684613493039550856340059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32cd75a23019a2b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9893836030001331195529 : Int) * (173901805995027077625226126545196179024023274777462684613493039550856340059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1720555953835900398740694693152170016403482664921795204376479755658199293656989245898007844396211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH2) = N3.frac (-1720555953835900398740694693152170016403482664921795204376479755658199293656989245898007844396211) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1720555953835900398740694693152170016403482664921795204376479755658199293656989245898007844396211 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH2)) = N3.frac (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH2)) = q11EdgeS004G015082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F02AtanDown ^ 2) 1 4 q11EdgeS004G015082F02AtanH2 q11EdgeS004G015082F02AtanH1 q11EdgeS004G015082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a4cc7113f6a02a8 : q11EdgeS004G015082F02AtanH0 = N3.frac (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanH0_exact : hsum (-q11EdgeS004G015082F02AtanDown ^ 2) 0 6 = q11EdgeS004G015082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge8 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (-9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F02AtanH0 = N3.frac (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a4cc7113f6a02a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F02AtanH1 = N3.frac (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23760f875ad96c4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9893836030001331195529 : Int) * (350717304973114263196437886824823928893042763523925911836885385535008055460148701507890736500138829 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3469939508287962951828143271496878513451811923704142586028388964845068035454367096132892232077432106068858371917044095541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH1) = N3.frac (-3469939508287962951828143271496878513451811923704142586028388964845068035454367096132892232077432106068858371917044095541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3469939508287962951828143271496878513451811923704142586028388964845068035454367096132892232077432106068858371917044095541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH1)) = N3.frac (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F02AtanDown ^ 2)) * q11EdgeS004G015082F02AtanH1)) = q11EdgeS004G015082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F02AtanDown ^ 2) 0 5 q11EdgeS004G015082F02AtanH1 q11EdgeS004G015082F02AtanH0 q11EdgeS004G015082F02AtanH1_exact hBridge33
theorem q11EdgeS004G015082F02AtanP0_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_447167f714ae6598 : q11EdgeS004G015082F02AtanP1 = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanP1_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP1 = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_447167f714ae6598
  have hBridge2 : q11EdgeS004G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge10 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9893836030001331195529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02AtanP0 * (q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9893836030001331195529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9893836030001331195529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F02AtanP0 * (q11EdgeS004G015082F02AtanDown ^ 2)) = q11EdgeS004G015082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02AtanDown ^ 2) 0 q11EdgeS004G015082F02AtanP0 q11EdgeS004G015082F02AtanP1 q11EdgeS004G015082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19e86ad267365443 : q11EdgeS004G015082F02AtanP2 = N3.frac (97887991388552502160575591991821536429589841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanP2_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP2 = N3.frac (97887991388552502160575591991821536429589841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19e86ad267365443
  have hBridge2 : q11EdgeS004G015082F02AtanP1 = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_447167f714ae6598
  have hBridge3 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge10 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9893836030001331195529 : Int) * (9893836030001331195529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97887991388552502160575591991821536429589841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02AtanP1 * (q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (97887991388552502160575591991821536429589841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97887991388552502160575591991821536429589841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97887991388552502160575591991821536429589841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F02AtanP1 * (q11EdgeS004G015082F02AtanDown ^ 2)) = q11EdgeS004G015082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02AtanDown ^ 2) 1 q11EdgeS004G015082F02AtanP1 q11EdgeS004G015082F02AtanP2 q11EdgeS004G015082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dc33efb54d6006b0 : q11EdgeS004G015082F02AtanP3 = N3.frac (968487736104520783479434869179921303525159568041632210619643020889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanP3_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP3 = N3.frac (968487736104520783479434869179921303525159568041632210619643020889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc33efb54d6006b0
  have hBridge2 : q11EdgeS004G015082F02AtanP2 = N3.frac (97887991388552502160575591991821536429589841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19e86ad267365443
  have hBridge3 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge10 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97887991388552502160575591991821536429589841 : Int) * (9893836030001331195529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (968487736104520783479434869179921303525159568041632210619643020889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02AtanP2 * (q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (968487736104520783479434869179921303525159568041632210619643020889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (968487736104520783479434869179921303525159568041632210619643020889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (968487736104520783479434869179921303525159568041632210619643020889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F02AtanP2 * (q11EdgeS004G015082F02AtanDown ^ 2)) = q11EdgeS004G015082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02AtanDown ^ 2) 2 q11EdgeS004G015082F02AtanP2 q11EdgeS004G015082F02AtanP3 q11EdgeS004G015082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_44b1aa3592784841 : q11EdgeS004G015082F02AtanP4 = N3.frac (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanP4_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP4 = N3.frac (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44b1aa3592784841
  have hBridge2 : q11EdgeS004G015082F02AtanP3 = N3.frac (968487736104520783479434869179921303525159568041632210619643020889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc33efb54d6006b0
  have hBridge3 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge10 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (968487736104520783479434869179921303525159568041632210619643020889 : Int) * (9893836030001331195529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02AtanP3 * (q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F02AtanP3 * (q11EdgeS004G015082F02AtanDown ^ 2)) = q11EdgeS004G015082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02AtanDown ^ 2) 3 q11EdgeS004G015082F02AtanP3 q11EdgeS004G015082F02AtanP4 q11EdgeS004G015082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9cb476bad4a6c02 : q11EdgeS004G015082F02AtanP5 = N3.frac (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanP5_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP5 = N3.frac (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9cb476bad4a6c02
  have hBridge2 : q11EdgeS004G015082F02AtanP4 = N3.frac (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44b1aa3592784841
  have hBridge3 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge10 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9582058858085328820016855142674297346143088756925361849793161337894270085778983490405281 : Int) * (9893836030001331195529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02AtanP4 * (q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F02AtanP4 * (q11EdgeS004G015082F02AtanDown ^ 2)) = q11EdgeS004G015082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02AtanDown ^ 2) 4 q11EdgeS004G015082F02AtanP4 q11EdgeS004G015082F02AtanP5 q11EdgeS004G015082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5db57388e23464ea : q11EdgeS004G015082F02AtanP6 = N3.frac (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanP6_exact : (q11EdgeS004G015082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G015082F02AtanP6 = N3.frac (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5db57388e23464ea
  have hBridge2 : q11EdgeS004G015082F02AtanP5 = N3.frac (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9cb476bad4a6c02
  have hBridge3 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99467763773 : Int) * (-99467763773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9893836030001331195529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F02AtanDown ^ 2) = (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanDown) := pow_two q11EdgeS004G015082F02AtanDown
  have hBridge10 : (q11EdgeS004G015082F02AtanDown ^ 2) = N3.frac (9893836030001331195529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94803319171718038687790644653107454921474441760486459335418496901942485531179077984759835889379022324465188649 : Int) * (9893836030001331195529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F02AtanP5 * (q11EdgeS004G015082F02AtanDown ^ 2)) = N3.frac (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F02AtanP5 * (q11EdgeS004G015082F02AtanDown ^ 2)) = q11EdgeS004G015082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F02AtanDown ^ 2) 5 q11EdgeS004G015082F02AtanP5 q11EdgeS004G015082F02AtanP6 q11EdgeS004G015082F02AtanP5_exact hBridge19
def q11EdgeS004G015082F02AtanSeries : QI := ⟨((-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131 : Rat) / (6435 * 2 ^ 520)), ((-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G015082F02AtanShifted : QI := ⟨((325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557 : Rat) / (613689422607421875 * 2 ^ 520)), ((325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G015082F02AtanPositive : QI := ⟨((2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G015082F02AtanValue : QI := ⟨((1556949678263 : Rat) / 1099511627776), ((1556949678265 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9f522755f9ba066a : q11EdgeS004G015082F02AtanSeries.lo = N3.frac (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8ce6804173dccaf : q11EdgeS004G015082F02AtanSeries.hi = N3.frac (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanSeries_exact : atser q11EdgeS004G015082F02AtanRatio = q11EdgeS004G015082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082F02AtanRatio q11EdgeS004G015082F02AtanDown q11EdgeS004G015082F02AtanUp q11EdgeS004G015082F02AtanH0 q11EdgeS004G015082F02AtanP6 q11EdgeS004G015082F02AtanSeries
    q11EdgeS004G015082F02AtanDown_exact q11EdgeS004G015082F02AtanUp_exact q11EdgeS004G015082F02AtanH0_exact q11EdgeS004G015082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F02AtanDown = N3.frac (-99467763773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082F02AtanUp = N3.frac (-24866940943) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G015082F02AtanH0 = N3.frac (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a4cc7113f6a02a8
  have hBridge7 : q11EdgeS004G015082F02AtanP6 = N3.frac (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5db57388e23464ea
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-99467763773 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99467763772 rfl
  have hBridge11 : q11EdgeS004G015082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-99467763773 : Int) * (1274743750144731788927851846869993999279752555526761496265147992522775504862882024245541557641590794454703211754592965125579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-126795910210504316141519264444806332562285959335028978090213762293140604240011961943623586203948216142751817415630249902878719251849567 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanH0) = N3.frac (-126795910210504316141519264444806332562285959335028978090213762293140604240011961943623586203948216142751817415630249902878719251849567) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082F02AtanDown) = N3.frac (99467763773) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-99467763773) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (99467763773 : Int) * (937968494984859889924812752202191224896734897013985597522852710240414289750553016335950907997936920023642749029327942716445690350321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) = N3.frac (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) / (13 : Rat)) = N3.frac (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-126795910210504316141519264444806332562285959335028978090213762293140604240011961943623586203948216142751817415630249902878719251849567 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanH0) - (((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) / (13 : Rat))) = N3.frac (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-126795910210504316141519264444806332562285959335028978090213762293140604240011961943623586203948216142751817415630249902878719251849567 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (93297628685670378742544057567305542291001943055192602491627367351266346610561582525016974924063645932266890535393516855067495849949634842721133 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1992729045775172977435683464264347758614308275670408622220056045668081720107810401034087477519083019347321615764124514738235273721690159530716361120955964774461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanH0) + (((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) / (13 : Rat))) = N3.frac (-1992729045775172977435683464264347758614308275670408622220056045668081720107810401034087477519083019347321615764124514738235273721690159530716361120955964774461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-24866940943 : Int) * 1099511627776 - (-99467763773 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G015082F02AtanUp - q11EdgeS004G015082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1992729045775172977435683464264347758614308275670408622220056045668081720107810401034087477519083019347321615764124514738235273721690159530716361120955964774461 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanH0) + (((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F02AtanUp - q11EdgeS004G015082F02AtanDown)) = N3.frac (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082F02AtanSeries.lo = N3.frac (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f522755f9ba066a
  have hBridge53 : q11EdgeS004G015082F02AtanSeries.hi = N3.frac (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8ce6804173dccaf
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanH0) - (((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) / (13 : Rat))) = q11EdgeS004G015082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082F02AtanDown * q11EdgeS004G015082F02AtanH0) + (((-q11EdgeS004G015082F02AtanDown) * q11EdgeS004G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F02AtanUp - q11EdgeS004G015082F02AtanDown)) = q11EdgeS004G015082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_abeea91c0e38741e : q11EdgeS004G015082F02AtanShifted.lo = N3.frac (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66ebb1a1ca293651 : q11EdgeS004G015082F02AtanShifted.hi = N3.frac (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanShifted_exact : atanS q11EdgeS004G015082F02AtanReduced = q11EdgeS004G015082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082F02AtanReduced q11EdgeS004G015082F02AtanRatio q11EdgeS004G015082F02AtanIndex q11EdgeS004G015082F02AtanSeries q11EdgeS004G015082F02AtanShifted
    q11EdgeS004G015082F02AtanIndex_exact q11EdgeS004G015082F02AtanRatio_exact q11EdgeS004G015082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082F02AtanSeries.lo = N3.frac (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f522755f9ba066a
  have hBridge9 : q11EdgeS004G015082F02AtanSeries.hi = N3.frac (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8ce6804173dccaf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1992729045775265342088082277939302877231299908157276714143680686344548431201488154717231933485782786152496438773597458959865313303376676351607811259450258696131 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G015082F02AtanSeries.lo) = N3.frac (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1992729045755084525514400054255407180440589250492916393172006956312303045072621133894782285753608849574108044929711028436469022103357951807220141005009987491901 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G015082F02AtanSeries.hi) = N3.frac (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082F02AtanShifted.lo = N3.frac (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abeea91c0e38741e
  have hBridge21 : q11EdgeS004G015082F02AtanShifted.hi = N3.frac (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66ebb1a1ca293651
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G015082F02AtanSeries.lo) = q11EdgeS004G015082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G015082F02AtanSeries.hi) = q11EdgeS004G015082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5f1656a1fe48b81c : q11EdgeS004G015082F02AtanPositive.lo = N3.frac (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_516356923ebcdfce : q11EdgeS004G015082F02AtanPositive.hi = N3.frac (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F02AtanPositive_exact : atanP q11EdgeS004G015082F02AtanMagnitude = q11EdgeS004G015082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082F02AtanMagnitude q11EdgeS004G015082F02AtanReduced q11EdgeS004G015082F02AtanShifted q11EdgeS004G015082F02AtanPositive
    q11EdgeS004G015082F02AtanReduced_exact q11EdgeS004G015082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F02AtanMagnitude = N3.frac (25397695573439698549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (25397695573439698549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21435494993752198548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082F02AtanShifted.lo = N3.frac (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abeea91c0e38741e
  have hBridge24 : q11EdgeS004G015082F02AtanShifted.hi = N3.frac (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66ebb1a1ca293651
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (325988184152449799420874592804339871529242909571643497742396060147522795872411141773956549122684887034918002448407538799734559570117099556784935896871775371509417653880987219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F02AtanShifted.hi) = N3.frac (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (325988184150525206771619107591361873720155233589506858497858463808424098549725862577950859681257860927721474477946371408465334166920487783689180296207784606208293665533616557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F02AtanShifted.lo) = N3.frac (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082F02AtanPositive.lo = N3.frac (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f1656a1fe48b81c
  have hBridge46 : q11EdgeS004G015082F02AtanPositive.hi = N3.frac (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_516356923ebcdfce
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F02AtanShifted.hi) = q11EdgeS004G015082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F02AtanShifted.lo) = q11EdgeS004G015082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082F02AtanValue_exact : atanI q11EdgeS004G015082F02AtanArgument = q11EdgeS004G015082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082F02AtanArgument q11EdgeS004G015082F02AtanMagnitude q11EdgeS004G015082F02AtanPositive q11EdgeS004G015082F02AtanValue
    q11EdgeS004G015082F02AtanMagnitude_exact q11EdgeS004G015082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F02AtanArgument = N3.frac (25397695573439698549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (25397695573439698549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25397695573439698549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F02AtanPositive.lo = N3.frac (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f1656a1fe48b81c
  have hBridge10 : q11EdgeS004G015082F02AtanPositive.hi = N3.frac (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_516356923ebcdfce
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1556949678263 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1581107586771238297360429727910919876318937275365877755490732161597000777574585394369761095488645674333281405194136776050218056924263204314907013652613590410422456737842855936 rfl
  have hInt13 : (2982779384199049762003835211176431336603533206704346010527287129377136797582546237170130014834441877463178686979857188973155328352701771215658460100073216648988428022139871661 : Int) * 1099511627776 < ((1556949678263 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 525319269409928995993057841997640178132471881262834436541765833772861320411822681697623208923073650793314176041948129644213247663014046114909893851149865589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G015082F02AtanPositive.lo) = N3.frac (1556949678263) 1099511627776 := root129_rdn_cert (1556949678263 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1556949678265 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1590792738758897892179266058900038245271161137679381413200194745815307983644291406051352252720640211975372694033585808049826060788563833914665546332828867716188161206206332927 rfl
  have hInt17 : (2982779384200974354663622830670315170879388320536025450044081771499379055865394006342985014765800943950712136472376952990057531662078807517226372223673593666438636548006059603 : Int) * 1099511627776 ≤ (1556949678265 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 515634117422269401174221511008521809180248018949330778832303249554554114342116670016032051691079113151222887202499097644605243798713416515151361170934588283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G015082F02AtanPositive.hi) = N3.frac (1556949678265) 1099511627776 := root129_rup_cert (1556949678265 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082F02AtanValue.lo = N3.frac (1556949678263) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082F02AtanValue.hi = N3.frac (1556949678265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1556949678263 : Int) * 1099511627776 = (1556949678263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082F02AtanPositive.lo) = q11EdgeS004G015082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1556949678265 : Int) * 1099511627776 = (1556949678265 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082F02AtanPositive.hi) = q11EdgeS004G015082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082F02 : EV := ⟨⟨((1939917173061 : Rat) / 549755813888), ((969958587493 : Rat) / 274877906944)⟩, ⟨((3392382419031 : Rat) / 2199023255552), ((424047802587 : Rat) / 274877906944)⟩, ⟨((1556949678263 : Rat) / 1099511627776), ((1556949678265 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082F02AtU_exact : edge q11EdgeS004G015082F02U q11EdgeS004G015082Y = q11EdgeS004G015082F02 := by
  refine q11Edge082_exact q11EdgeS004G015082F02U q11EdgeS004G015082Y q11EdgeS004G015082F02LogArgument q11EdgeS004G015082F02AtanArgument q11EdgeS004G015082F02LogValue q11EdgeS004G015082F02AtanValue q11EdgeS004G015082F02
    q11EdgeS004G015082F02LogArgument_exact q11EdgeS004G015082F02AtanArgument_exact q11EdgeS004G015082F02LogValue_exact q11EdgeS004G015082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F02U = N3.frac (25397695573439698549) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (25397695573439698549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25397695573439698549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082F02LogValue.lo = N3.frac (3392382419031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082F02LogValue.hi = N3.frac (424047802587) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3392382419031 : Int) * (2199023255552 : Int) = (3392382419031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) = N3.frac (3392382419031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (424047802587 : Int) * (274877906944 : Int) = (424047802587 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) = N3.frac (424047802587) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082F02AtanValue.lo = N3.frac (1556949678263) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082F02AtanValue.hi = N3.frac (1556949678265) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3392382419031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1193359163479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) - (1 : Rat)) = N3.frac (1193359163479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25397695573439698549 : Int) * (1193359163479 : Int) * (12085641216716310071486709760000 : Int) = (30308572743814299871084570091971 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) - (1 : Rat))) = N3.frac (30308572743814299871084570091971) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1556949678263 : Int) * (302141030417907751787167744 : Int) = (308447345887896260904140625 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.lo) = N3.frac (308447345887896260904140625) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30308572743814299871084570091971 : Int) * 302141030417907751787167744 + (308447345887896260904140625 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (42646466579330150307250195091971 : Int) * 12085641216716310071486709760000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.lo)) = N3.frac (42646466579330150307250195091971) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((424047802587 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (149169895643 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) - (1 : Rat)) = N3.frac (149169895643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25397695573439698549 : Int) * (149169895643 : Int) * (1510705152089538758935838720000 : Int) = (3788571598262682875107708522007 : Int) * 5495913327066005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) - (1 : Rat))) = N3.frac (3788571598262682875107708522007) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1556949678265 : Int) * (302141030417907751787167744 : Int) = (308447345888292480962109375 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.hi) = N3.frac (308447345888292480962109375) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3788571598262682875107708522007 : Int) * 302141030417907751787167744 + (308447345888292480962109375 : Int) * 1510705152089538758935838720000) * (1510705152089538758935838720000 : Int) = (5330808327704145279918255397007 : Int) * 1510705152089538758935838720000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.hi)) = N3.frac (5330808327704145279918255397007) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3879834346122 : Int) * 12085641216716310071486709760000 ≤ (42646466579330150307250195091971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10458817860166901963804687466496 rfl
  have hInt80 : (42646466579330150307250195091971 : Int) * 1099511627776 < ((3879834346122 : Int)+1) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1626823356549408107682022293503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.lo))) = N3.frac (3879834346122) 1099511627776 := root129_rdn_cert (3879834346122 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1510705152089538758935838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3879834349972 : Int)-1) * 1510705152089538758935838720000 < (5330808327704145279918255397007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684910500668267874371011346431 rfl
  have hInt84 : (5330808327704145279918255397007 : Int) * 1099511627776 ≤ (3879834349972 : Int) * 1510705152089538758935838720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825794651421270884564827373568 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.hi))) = N3.frac (3879834349972) 1099511627776 := root129_rup_cert (3879834349972 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082F02.g.lo = N3.frac (1939917173061) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3879834346122 : Int) * 549755813888 = (1939917173061 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.lo))) = q11EdgeS004G015082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082F02.g.hi = N3.frac (969958587493) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3879834349972 : Int) * 274877906944 = (969958587493 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F02AtanValue.hi))) = q11EdgeS004G015082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082F02.l.lo = N3.frac (3392382419031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3392382419031 : Int) * 2199023255552 = (3392382419031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.lo) = q11EdgeS004G015082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082F02.l.hi = N3.frac (424047802587) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (424047802587 : Int) * 274877906944 = (424047802587 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F02LogValue.hi) = q11EdgeS004G015082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082F02.a.lo = N3.frac (1556949678263) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1556949678263 : Int) * 1099511627776 = (1556949678263 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082F02AtanValue.lo = q11EdgeS004G015082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082F02.a.hi = N3.frac (1556949678265) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1556949678265 : Int) * 1099511627776 = (1556949678265 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082F02AtanValue.hi = q11EdgeS004G015082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082F02_exact : edge (q11EdgeS004G015082X + frequencyEdge 2) q11EdgeS004G015082Y = q11EdgeS004G015082F02 := by
  rw [q11EdgeS004G015082F02U_exact]
  exact q11EdgeS004G015082F02AtU_exact

end Li2Lean.P0.Q11Data
end
